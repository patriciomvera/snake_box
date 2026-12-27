import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38729 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 123156108116112) (lf 1035940075756372044) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023044291) (lf 9371954912317672259668) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023779) (lf 909811794506760218) (lf 15504023779) (lf 15504023779))) (node (node (lf 756688309476966532) (lf 126455917625355) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 792726454291169416) (lf 1053936877918814252) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968211596) (lf 7453277314084833198088) (lf 114362968211596) (lf 114362968211596)) (node (lf 827469) (lf 8191264187117543702566) (lf 827469) (lf 827469))) (node (node (lf 10134659219) (lf 119858848268378) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 128654940913736) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 7453250294686092181516) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711134344) (lf 1008905283047260188) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341883) (lf 1144037462869262432) (lf 8523341883) (lf 8523341883)) (node (lf 1558295504352788506) (lf 8191327227616722354196) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1053962170847281242) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9371981935014948159574) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369781444) (lf 7969786161343779700768) (lf 15369781444) (lf 15369781444))) (node (node (lf 774704907479523460) (lf 1035945568885194763) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204361715875) (lf 8486466138791496826924) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 7969885227341442498568) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 7969903260431649685546) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 117657945423944) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 1035944474608189524) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 8191264172823892541452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 972891875701358672) (lf 3326217) (lf 3326217))) (node (node (lf 119857237680274) (lf 837764099965665324) (lf 119857237680274) (lf 119857237680274)) (node (lf 175926021586976) (lf 1008918473160097864) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825498701911) (lf 7453232285785140805654) (lf 69825498701911) (lf 69825498701911)) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 918833291573428268) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8855473108646722584676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255434215590) (lf 7969930276531855818784) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1433745) (lf 1053928084913078300) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 9371981911925203976236) (lf 11879686315) (lf 11879686315)) (node (lf 132505178595533) (lf 5903624713299868942348) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 909823888732012592) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309074) (lf 1144031963297857622) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 1144034164200161370) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 7453178241490100633620) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 86322065875085) (lf 116560313516116) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 1035947767908483144) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202833862871) (lf 909809595080851478) (lf 140202833862871) (lf 140202833862871)) (lf 3195211))) (node (node (node (lf 1122439) (lf 98967589584903) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 1035927981396901932) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 7969660047360073564168) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 7674755351953225105444) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436219409) (lf 98967590469676) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 918836590645182522) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 7969669056758351577100) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 891817186803892286) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198214) (lf 100066833694748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325083) (lf 954865387798429754) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 7010555462912068419604) (lf 5973385289) (lf 5973385289)) (lf 3490077)) (node (node (lf 6375596055) (lf 131953610522736) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 8855419052257054507084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457315920) (lf 7453250302382673575962) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 963886879764824148) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 8855473099850629562452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772475619) (lf 972862189290061850) (lf 15772475619) (lf 15772475619))) (node (node (lf 352267) (lf 116560447463508) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 972868785957175334) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 128654941290602) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 963882482523619404) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551708308) (lf 7969786150348663422988) (lf 118761551708308) (lf 118761551708308)) (node (lf 3252619) (lf 972885278631592004) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 1080962877085319196) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309487) (lf 1144039661892517988) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 6493947550754970746902) (lf 122610245001371) (lf 122610245001371)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 1315106069726666756) (lf 1080987067146436704) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57730333745221) (lf 8486529214475047567450) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 7969849211738563002400) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 1035953265466703883) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 8634058105779951190060) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53331750412361) (lf 7969903241739952013320) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584161873) (lf 8191327239711350259754) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136283283) (lf 131951596798024) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 981902378591273046) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 936825695689637900) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 999917871914795096) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 963864889532268588) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1080976068271767624) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 7010555464011580047382) (lf 69825364451415) (lf 69825364451415)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 12080840711) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1008905284121002028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813212455107) (lf 8855491124144743727206) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108012517094375590) (lf 7453232293481722200100) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 12080971928) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 12215287880) (lf 11879686309) (lf 11879686309)) (node (lf 132505178579089) (lf 6493920523659648335884) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 972874283515314224) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1144034162321113178) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 1080987067951743072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076770979996205891734) (lf 7231844334202947633172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227927)) (node (node (lf 10805813397) (lf 125356406538340) (lf 10805813397) (lf 10805813397)) (node (lf 46734143692805) (lf 1144037459110920264) (lf 46734143692805) (lf 46734143692805)) (node (lf 140202699612367) (lf 6125039693076896153626) (lf 140202699612367) (lf 140202699612367)) (lf 3342667))) (node (node (node (lf 1122313) (lf 12215287943) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 837764093523214380) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 7969669054559328321544) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772434634) (lf 8191327236412815376420) (lf 15772434634) (lf 15772434634))) (node (node (lf 14026940557) (lf 954857689203769388) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1026922981702271034) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 7453178237092054122508) (lf 14698602707) (lf 14698602707)) (node (lf 860249) (lf 909831585313407038) (lf 860249) (lf 860249))) (node (node (lf 119307280507029) (lf 1026913084487008284) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911211163) (lf 1053944579600760890) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509721) (lf 7969849205141493235732) (lf 123709622509721) (lf 123709622509721)) (lf 3244321)) (node (node (lf 2214830097) (lf 1080966176425508922) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 7969786158045244817434) (lf 123710025179345) (lf 123710025179345)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1080980470076670036) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 9371927891819419615318) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 738678306798600224) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 1035930175722176523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 7896161321232462676012) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 855758703373565960) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 7231979454286396899370) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 12215058504) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328720) (lf 1035940076561678412) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 7969849200743446724620) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 8191327255104513048646) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1144014371380248604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 1026922976333332538) (lf 105015844192430) (lf 105015844192430)) (node (lf 122060489179290) (lf 8191048005539336503318) (lf 122060489179290) (lf 122060489179290)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1144039660952993892) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 9372026973210245202010) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 7969876233336327274528) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 92369446961180) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 8634085127377715462188) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 8191291192222633558024) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174940336) (lf 855780693203468336) (lf 16174940336) (lf 16174940336))) (node (node (lf 99516071190661) (lf 1026937273474383956) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170901) (lf 1053959972629332054) (lf 12148170901) (lf 12148170901)) (node (lf 119311441649815) (lf 7010438369321756573716) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 18143888187405) (lf 1035922483570327596) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1053958868151468104) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 7969849206241004863510) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 117657945825366) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1080962878159061036) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 5903588682303826657288) (lf 129206375243971) (lf 129206375243971)) (node (lf 7047274569) (lf 7453277329477995986980) (lf 7047274569) (lf 7047274569))) (node (node (lf 2214731789) (lf 112161461567564) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 119858982715482) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118928) (lf 7453151215494289850380) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974951) (lf 7674728344649111994430) (lf 974951) (lf 974951))) (node (node (lf 1252047977422446598) (lf 1144037460855996512) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9076653868811560468630) (lf 1080989266974998628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7453223277486374420500) (lf 53332287348821) (lf 53332287348821)) (lf 3162395)) (node (node (lf 2214846491) (lf 139650057699454) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1144039658134208584) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621479630) (lf 7305631313796454940698) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293521))) (node (node (node (lf 1188989884648439812) (lf 112162266734668) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8486322024707362447494) (lf 8855274919476792344620) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082885) (lf 7969687068957837836296) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 7231979452087373643814) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879587985) (lf 1035922482496585772) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1144016572014116922) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7305631306099873546252) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 936853183077679166) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954912905) (lf 8412490002516081475612) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532061) (lf 1080976072969683020) (lf 1532061) (lf 1532061)) (node (lf 119311374647448) (lf 7969876226739257507860) (lf 119311374647448) (lf 119311374647448)) (lf 3227941)) (node (node (lf 10625756950164884652048) (lf 125355600674888) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 8265105231896812109908) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958062288) (lf 8191210137324945391642) (lf 123709958062288) (lf 123709958062288)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1080981569588297814) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 8634103164865969160278) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 7453250305681208459296) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 963886877550231636) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 8634031084182186917932) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 7969876220142187741192) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 7453376411968333201450) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509573) (lf 139650191786110) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959840803) (lf 963886880570130516) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 7453376395475658784780) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 8191327257303536304202) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 8855464061865049227292) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 8486529196882861523002) (lf 516145) (lf 516145)) (node (lf 53332690034775) (lf 8191075027137100775446) (lf 53332690034775) (lf 53332690034775)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 1144046258022760560) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527523827993837576) (lf 9371972933313251541088) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214782563847118569510) (lf 7969903254934091546656) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647199) (lf 85772108103708) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 8855464070661142249516) (lf 3020251173) (lf 3020251173)) (node (lf 101553901283135817486237712) (lf 972852293685411848) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 7969885249331675054128) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 1008923974476496982) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 1026940573888315482) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 5903651739295679725588) (lf 118211661586583) (lf 118211661586583)) (lf 3326223)) (node (node (lf 1279039888305586188) (lf 12215287976) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 1026938369496236104) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 7969885235038023893014) (lf 123710025195735) (lf 123710025195735)) (lf 3342663))) (node (node (node (lf 73735) (lf 12080971911) (lf 73735) (lf 73735)) (node (lf 1324114368627269638) (lf 918834391085056044) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 129207314768067) (lf 5682263782215928414216) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282160193960349040712) (lf 7453340379872779288612) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288473609) (lf 126455112728678) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 128655075737706) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 666609717644263436) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7453376422963449479230) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 1080990364607578214) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629402) (lf 1144040761269928038) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288983) (lf 7010528441314304147476) (lf 6510288983) (lf 6510288983)) (lf 3293467)) (node (node (lf 2080595991) (lf 116560447733844) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 8634031101774372962380) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 7453223280784909303834) (lf 53332690018385) (lf 53332690018385)) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 123157382692871) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 981879282807144492) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968260804) (lf 7453223270889304653832) (lf 114362968260804) (lf 114362968260804)) (node (lf 876589) (lf 7453376409769309945894) (lf 876589) (lf 876589))) (node (node (lf 1204243) (lf 12080840776) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 119858847760456) (lf 7583703085) (lf 7583703085)) (node (lf 1531272257522516036) (lf 7969732107153134878732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114775742) (lf 7674737355146901635140) (lf 17114775742) (lf 17114775742))) (node (node (lf 720660063086346376) (lf 98966516072476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102266662387868) (lf 1144030865799495764) (lf 102266662387868) (lf 102266662387868)) (node (lf 52232909840411) (lf 7969903248337021779988) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 123705863905425) (lf 954875282463555660) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217821732469624815622) (lf 8412724220483030745172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709555343520) (lf 7969885237237047148570) (lf 123709555343520) (lf 123709555343520)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 123156108083344) (lf 1053954474265886796) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 8486529211176512684116) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772459235) (lf 7969930273233320935450) (lf 15772459235) (lf 15772459235))) (node (node (lf 756688309946753158) (lf 128654941151338) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 92919873962120) (lf 1080958476085690412) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 7969786148149640167432) (lf 1695823) (lf 1695823)) (node (lf 827437) (lf 909818391173873702) (lf 827437) (lf 827437))) (node (node (lf 10403094675) (lf 123157383151712) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 131953475846216) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 7969759128750899150860) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075))) (node (node (lf 972865490711117960) (lf 1026919681556774940) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8523341871) (lf 1035953270835429476) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287405265141786) (lf 972858890352525332) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1315075282931302404) (lf 1080983768611553370) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933703852101) (lf 9372026971011221946454) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369781412) (lf 792721502327144480) (lf 15369781412) (lf 15369781412))) (node (node (lf 918820095555379332) (lf 1144031961552699403) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 8634040091381441675308) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913489) (lf 8191264189316566958122) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 123155503644744) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550856883) (lf 1053958873117704276) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 909804097522712588) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 972891876104011856) (lf 3178765) (lf 3178765))) (node (node (lf 119859250954395) (lf 94569274867756) (lf 119859250954395) (lf 119859250954395)) (node (lf 1597507) (lf 1026932871938015304) (lf 1597507) (lf 1597507)) (node (lf 69825498701903) (lf 7010528442413815775254) (lf 69825498701903) (lf 69825498701903)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 954862088592457772) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 9371981942711529554020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008761233574) (lf 8191327234213792120864) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1695889) (lf 1080949682677350428) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 8855491092258906521644) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353743) (lf 6051198665889813790732) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 909823889134665776) (lf 2023603) (lf 2023603))) (node (node (lf 7822230218758660702340) (lf 1008926173499752538) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322647) (lf 1026943872423198816) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 7969687075554907602964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293461)) (node (node (lf 10537361557) (lf 117659825143894) (lf 10537361557) (lf 10537361557)) (node (lf 55531042021443) (lf 1144034160575987784) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202833862863) (lf 7969930271034297679894) (lf 140202833862863) (lf 140202833862863)) (lf 3244363))) (node (node (node (lf 1237127) (lf 100067101958188) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 1053942379906416684) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 7010438362724686807048) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 7969903257133114802212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 100067102097452) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 954865387664212026) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 7010456379322219577356) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7674755366246876266558) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 963862689703706652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550758555) (lf 981886985562701882) (lf 12550758555) (lf 12550758555)) (node (lf 6510288969) (lf 7453277320681902964756) (lf 6510288969) (lf 6510288969)) (lf 3522845)) (node (node (lf 6375858207) (lf 139650191917182) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 8634085144969901506636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1585320401457315872) (lf 7969759136447480545306) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1008922876038611028) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 8855491114249139077204) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007363) (lf 7010501426313609642016) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 123157517230176) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 8412634126500250615852) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 7453340364479616499720) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 7453277332776530870314) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 131953476173936) (lf 12013723795) (lf 12013723795)) (node (lf 132503030800529) (lf 981896881033134156) (lf 132503030800529) (lf 132503030800529)) (node (lf 972894631594852500) (lf 792710507210866700) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260675) (lf 7969930297422576746566) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1144013271868620828) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 1053968768856572006) (lf 140200551866551) (lf 140200551866551)) (node (lf 120410684874907) (lf 7010456384819777716246) (lf 120410684874907) (lf 120410684874907)) (lf 3178801))) (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 1035953269895905380) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933166948361) (lf 8855464095949909688410) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 855771897110446112) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 1053968763756265483) (lf 139275) (lf 139275)) (node (lf 1053944578930204834) (lf 8855419034664868462636) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192783) (lf 8191264170624869285896) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 972870984980430890) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86321931657349) (lf 1008918476918358092) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 1008923976355545174) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 8191327223218675843084) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293453) (lf 118754638626904) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 981879288041783340) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 963886874261880904) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 7453277321781414592534) (lf 69825364451407) (lf 69825364451407)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 12080840839) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1026919682630516780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 120410416455883) (lf 9372026979807314968678) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047274597) (lf 7453250307880231714852) (lf 7047274597) (lf 7047274597))) (node (node (lf 113261375783046) (lf 12215189656) (lf 113261375783046) (lf 113261375783046)) (node (lf 97318390243469) (lf 112162401321036) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 7010429357724455305228) (lf 132506252353681) (lf 132506252353681)) (node (lf 135255098540210) (lf 972874283917967408) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1252017190627065862) (lf 1026943870544150624) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107989974220161174) (lf 1144037462735044704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 7305631310497920057364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079)) (node (node (lf 10805813389) (lf 126455918166118) (lf 10805813389) (lf 10805813389)) (node (lf 55531042086981) (lf 1035953265466703944) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 6493974574551758274586) (lf 140202699579599) (lf 140202699579599)) (lf 3178833))) (node (node (node (lf 1188959098322862084) (lf 12215287819) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 7527109346167288709164) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996941) (lf 5903651732698609958920) (lf 5167996941) (lf 5167996941)) (node (lf 15772434602) (lf 972867686445547556) (lf 15772434602) (lf 15772434602))) (node (node (lf 10805715081) (lf 963864888458526764) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 1035930180957028410) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 7969687071156861091852) (lf 14430134467) (lf 14430134467)) (node (lf 206716105719896) (lf 909831585716060222) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 88520954929289) (lf 1053934682251280412) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 116560447045704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622493337) (lf 8191210134026410508308) (lf 123709622493337) (lf 123709622493337)) (lf 3277089)) (node (node (lf 53328528777233) (lf 112161460944968) (lf 53328528777233) (lf 53328528777233)) (node (lf 47833655337027) (lf 8855473095452583051340) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025179297) (lf 7231979445490303877146) (lf 123710025179297) (lf 123710025179297)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3342697) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1008923975550238806) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 8412724221582542372950) (lf 57729259987013) (lf 57729259987013)) (node (lf 8634112179769926238370) (lf 7453232291282698944544) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81000834017446539126980612) (lf 126452897726536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 8265096202707324796972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324303) (lf 7453340383171314171946) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 125356540624996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026295952) (lf 1053954475071193164) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721031) (lf 855760901994168332) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 972886378143219782) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1026906483658915868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650796044470) (lf 8633995063081749282874) (lf 139650796044470) (lf 139650796044470)) (node (lf 120410617757850) (lf 7010483406417541988374) (lf 120410617757850) (lf 120410617757850)) (lf 3326257))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 1080990365681320038) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 8486529217773582450784) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798918) (lf 7453376406470775062560) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 774704908015599644) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 936823496263729160) (lf 53331750363153) (lf 53331750363153)) (node (lf 16174940336) (lf 855780693606121520) (lf 16174940336) (lf 16174940336))) (node (node (lf 117108257235077) (lf 1053958871238656084) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 1080981570393604182) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 7453160227091591118868) (lf 135804250415255) (lf 135804250415255)) (lf 3244303)) (node (node (lf 1279039888305635348) (lf 1053936882079842348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 1080980466318344264) (lf 13624729795) (lf 13624729795)) (node (lf 105785658228184424664121374) (lf 8191210135125922136086) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 126454038577163) (lf 13221666949) (lf 13221666949)) (node (lf 1324083581831888902) (lf 1144013272942362668) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 129207314784459) (lf 7010393326728413020168) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161893) (lf 7969786163542802956324) (lf 7584161893) (lf 7584161893))) (node (node (lf 3288473613) (lf 116559508078676) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 123157517598816) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 7674512144379207122956) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974935) (lf 7969876249829001691198) (lf 974935) (lf 974935))) (node (node (lf 10256777031044682629126) (lf 1035953268822163556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 1144039661758300260) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 7969732111551181389844) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 2214846487) (lf 102266796572730) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 1080990361923141704) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144037465621446862) (lf 7453205266386399789082) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3342673))) (node (node (node (lf 1188989885118226438) (lf 116560313245780) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8486322024707295297670) (lf 918828887084433452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 7453205256490795139080) (lf 114912724082829) (lf 114912724082829)) (node (lf 925803) (lf 7453340380972290916390) (lf 925803) (lf 925803))) (node (node (lf 14027071633) (lf 1080958478770372652) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 112162266251336) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 7453205258689818394636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563640382) (lf 8191327250706466537534) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307817394325) (lf 8855211860285916020764) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482925) (lf 963886880704348244) (lf 1482925) (lf 1482925)) (node (lf 123159866687640) (lf 7453376399873705295892) (lf 123159866687640) (lf 123159866687640)) (lf 3309861)) (node (node (lf 88521223381137) (lf 126455112319048) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630151012419) (lf 8412679184486756958292) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709958062240) (lf 7453367395972985421850) (lf 123709958062240) (lf 123709958062240)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1144031964371599446) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 8855464093750886432854) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139018789) (lf 7969759139746015428640) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 1008922873824018516) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 8855392013067104190508) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 882780300735184904) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 7969885246033140170794) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1243008891726479364) (lf 1053944577587494970) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282405043) (lf 981901279079645268) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7969885229540465754124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 972888577166475338) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 9371972895929856196636) (lf 120409073885339) (lf 120409073885339)) (node (lf 516129) (lf 8634103149472806371386) (lf 516129) (lf 516129)) (node (lf 53332690034767) (lf 7010501420816051503126) (lf 53332690034767) (lf 53332690034767)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 100067639132204) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 8634112177562782056544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 127008828350631) (lf 8191264183819008819232) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 954848893110747164) (lf 647215) (lf 647215)) (node (lf 3020251149) (lf 9371972904725949218860) (lf 3020251149) (lf 3020251149)) (node (lf 101553901350691461298487312) (lf 999873891047030792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811091) (lf 7674755358550294872112) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 1026938372986011734) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1035947773143072858) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 7010456383720266088468) (lf 135804653068487) (lf 135804653068487)) (lf 3178773)) (node (node (lf 88521223397525) (lf 102266662355002) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1053959967663112264) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 891795196571336726) (lf 123710025195727) (lf 123710025195727)) (lf 3408201))) (node (node (node (lf 188423) (lf 12215189639) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 954863188104085548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 5903624711100845686792) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1925227) (lf 7453367401470543560740) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 128654135984234) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 131953610621040) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 666609718046916620) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 7674737351848366751806) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 1080992563630833770) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 1080992565509881962) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5973401673) (lf 7453250299084138692628) (lf 5973401673) (lf 5973401673)) (lf 3375389)) (node (node (lf 4228112411) (lf 119858982617178) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 8043744298613848326220) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 7969732114849716273178) (lf 53332690018337) (lf 53332690018337)) (lf 3473749))) (node (node (node (lf 6198790635083801870468) (lf 123157383012448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 1008900880974020652) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 7453232278088559411208) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 925797) (lf 891803992664358950) (lf 925797) (lf 925797))) (node (node (lf 1543675923) (lf 112162266873932) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 123157382692936) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522515988) (lf 738667311682322444) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204243140798) (lf 7969885260326791331908) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7969714099905612644488) (lf 918833290499686428) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 1035945574254035030) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 909808495569223700) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711)) (node (node (lf 88521156264080) (lf 963882481718313036) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768226848774) (lf 8486511196778003169364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 7674755346455666966554) (lf 1859683) (lf 1859683)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1080976072030158924) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 8634103163766457532500) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789635) (lf 8191327230915257237530) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 139650057429118) (lf 106507) (lf 106507)) (node (lf 96768366002312) (lf 7822338316140471222316) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465227) (lf 792708308590264328) (lf 5436465227) (lf 5436465227)) (node (lf 630829) (lf 909818391576526886) (lf 630829) (lf 630829))) (node (node (lf 12013707411) (lf 125356406407268) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 139650057355336) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 765688909446594572) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 936856481612562500) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1035926880811532316) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 1053967669344944228) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 972858890755178516) (lf 122610245066955) (lf 122610245066955)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 1026943871617892448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 8412724223781565628506) (lf 57729796874309) (lf 57729796874309)) (node (lf 125909249589412) (lf 7231979448788838760480) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 918828891648401540) (lf 1035947767908483083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 8855401020266358947884) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 891787499989942280) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 909820590197129258) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 125354526933064) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 1080980470881976404) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 909804097925365772) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 999913473465630800) (lf 3195149) (lf 3195149))) (node (node (lf 981886983818403986) (lf 918828893258481708) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 1035940071326974024) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701855) (lf 7453250300183650320406) (lf 69825498701855) (lf 69825498701855)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 12080701451) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 963869287847215148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99740291233317385855918090) (lf 8855491123045232099428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108012517094375590) (lf 972865487422292000) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 1144000077460652060) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 9372026947921477763116) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 6124985642184786214924) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 7969930285327948841008) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 1035947771264024666) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1035951071677956192) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 693635713455046676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162391)) (node (node (lf 10537361549) (lf 119858848399450) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 1026943867054456904) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099727) (lf 8191327228716233981974) (lf 122610245099727) (lf 122610245099727)) (lf 3260747))) (node (node (node (lf 1368199) (lf 1035922479140667403) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 1080963977670688812) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 8191264186018032074788) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715085) (lf 94568201125932) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 981886985428484154) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7231817308207136849932) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7969903271426765963326) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929301) (lf 981877088213221404) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 1008908583326974010) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622509781) (lf 7969786154746709934100) (lf 123709622509781) (lf 123709622509781)) (lf 3178785)) (node (node (lf 1318945) (lf 1026922980896964666) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 8486529206778466173004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 7453277323980437848090) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473751)))) (node (node (node (node (lf 548875) (lf 3506535) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1026937274548125780) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 8412697199984778100822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 7453223284083444187168) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 125356540485732) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8633995055385167888428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7969849198544423469064) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574767) (lf 7969786166841337839658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 139650057568382) (lf 14161207443) (lf 14161207443)) (node (lf 797232803100295312) (lf 1008918478797406284) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112082825364) (lf 7231979437793722482700) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293443) (lf 8191291226307494019142) (lf 3293443) (lf 3293443))) (node (node (lf 32437673615379) (lf 837769596718497820) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200551866543) (lf 1144040761404145766) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060489244874) (lf 7453178242589612261398) (lf 122060489244874) (lf 122060489244874)) (lf 3211569))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 1053967668405420132) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729259970569) (lf 8634112174264247173210) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 855771897513099296) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 1080990361923141643) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 8412724198492798189612) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750395977) (lf 909801898902110216) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974480) (lf 7453340386469849055280) (lf 1974480) (lf 1974480))) (node (node (lf 99516339658901) (lf 963886878691082324) (lf 99516339658901) (lf 99516339658901)) (node (lf 6863008549520194945170) (lf 1026938374865059926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 972854492306014220) (lf 122610110881943) (lf 122610110881943)) (lf 3326221)) (node (node (lf 18143888236557) (lf 1008900885806055468) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1008922871206674504) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451359) (lf 7969786155846221561878) (lf 69825364451359) (lf 69825364451359)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 12215058567) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1035926881885274156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509478091) (lf 5460866824533992112136) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161895) (lf 7969759141945038684196) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187857) (lf 102265856917562) (lf 1187857) (lf 1187857)) (node (lf 11879686285) (lf 116560447832148) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670284) (lf 7231790286609372577804) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023543) (lf 7305793463174249873470) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 1053965468308422752) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 1035953270701211748) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 7453205263087864905748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463)) (node (node (lf 10537312397) (lf 128654941421674) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 1053967664244621384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926708973774) (lf 7010483408616565243930) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211601))) (node (node (node (lf 9740205138888510980100) (lf 102266662084666) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6715398561535624495238) (lf 8412553061706957799468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448837) (lf 6493947543058389352456) (lf 5436448837) (lf 5436448837)) (node (lf 15772237994) (lf 7453250308979743342630) (lf 15772237994) (lf 15772237994))) (node (node (lf 11879456905) (lf 1008900884732313644) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1053944579466543162) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 7010483400919983849484) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 7969930293024530235454) (lf 2089087) (lf 2089087))) (node (node (lf 119307817394327) (lf 810742501396021276) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532085) (lf 123157516910664) (lf 1532085) (lf 1532085)) (node (lf 123159866687700) (lf 855765300040679444) (lf 123159866687700) (lf 123159866687700)) (lf 3178789)) (node (node (lf 6509830173) (lf 116559507521608) (lf 6509830173) (lf 6509830173)) (node (lf 56629748359235) (lf 8855491109851092566092) (lf 56629748359235) (lf 56629748359235)) (node (lf 123710025113761) (lf 7453340374375221149722) (lf 123710025113761) (lf 123710025113761)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1026938374059753558) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 7969741125347505913888) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 126450682888203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 7969849217236121141290) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 128655075508330) (lf 1220629) (lf 1220629)) (node (lf 1080961228892078224) (lf 1080976072835465292) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775720983) (lf 7453367388276404027404) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 999907975907491910) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 8412670146501176623132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139650796044462) (lf 8412670162993851039802) (lf 139650796044462) (lf 139650796044462)) (node (lf 999919527894007962) (lf 7453205264187376533526) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 1080992564704575594) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 8634103170363527299168) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798886) (lf 7969885240535582031904) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647179) (lf 98966516727836) (lf 647179) (lf 647179)) (node (lf 3288703019) (lf 8486529189186280128556) (lf 3288703019) (lf 3288703019)) (node (lf 62127843385361) (lf 8191327221019652587528) (lf 62127843385361) (lf 62127843385361)) (node (lf 16174940336) (lf 7453367408067613327408) (lf 16174940336) (lf 16174940336))) (node (node (lf 117110136316053) (lf 1080980469002928212) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148056213) (lf 1144031965176905814) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631495) (lf 7969669061156398088212) (lf 122609976631495) (lf 122609976631495)) (lf 3260687)) (node (node (lf 1279039888305635340) (lf 1080958479844114476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 1144030862041055304) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424395685918) (lf 855766399552307222) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 98966516588572) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 837769597792239660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 7453115184498247565320) (lf 129206509461699) (lf 129206509461699)) (node (lf 7047258185) (lf 792723701350400036) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957261) (lf 123156577845344) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 125356540854372) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 7969660049559096819724) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800679) (lf 882809987549134910) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 1053967667331678308) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 1053968768722354278) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 7453232284685629177876) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 4228128799) (lf 12215189576) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1080992560946430024) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144036915530088654) (lf 7969714100451206758426) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3375445))) (node (node (node (lf 92918464454789) (lf 117659824873558) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824421) (lf 954857684640268332) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 7969714090555602108424) (lf 112713566560397) (lf 112713566560397)) (node (lf 876645) (lf 855775195645329446) (lf 876645) (lf 876645))) (node (node (lf 14027202705) (lf 12215287960) (lf 14027202705) (lf 14027202705)) (node (lf 855780697969082534) (lf 116560312827976) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 972881980096708670) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119307280490633) (lf 100067639001116) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482909) (lf 1008922876978135124) (lf 1482909) (lf 1482909)) (node (lf 123159866671256) (lf 7969885233938512265236) (lf 123159866671256) (lf 123159866671256)) (lf 3162407)) (node (node (lf 123705863938201) (lf 128654135607368) (lf 123705863938201) (lf 123705863938201)) (node (lf 98530627489893313900199942) (lf 8634040113371674230868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709957996704) (lf 7969876230037792391194) (lf 123709957996704) (lf 123709957996704)) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1026940573083009114) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 8634112172065223917654) (lf 57730333745223) (lf 57730333745223)) (node (lf 13134550210374361710628) (lf 765699904562872352) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112710479093893) (lf 1035944469373550603) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 8043744281021662281772) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 891806191687614506) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182981046450943836164) (lf 112160387203144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 1008922876843917396) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 7674755338759085572108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 972888577569128522) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 98967590600748) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228259873) (lf 8855464078357723643962) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701915) (lf 7453223278585886048278) (lf 69825498701915) (lf 69825498701915)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 837768498280611884) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663051) (lf 9372026976508780085344) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 909815092638990368) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 963856092365504540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8634112148975479734316) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 5534689831825006821388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 7969903263730184568880) (lf 679987) (lf 679987))) (node (node (lf 6641530511650192507012) (lf 1053959970750283862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 1053962171652587610) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 7231817312605183361044) (lf 122609976533143) (lf 122609976533143)) (lf 3195157)) (node (node (lf 88521223397517) (lf 12080971848) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1080981565829988424) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 7674755344256643710998) (lf 140202833862875) (lf 140202833862875)) (lf 3457353))) (node (node (node (lf 319495) (lf 126455112318987) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 981884785868357676) (lf 100616656707747) (lf 100616656707747)) (node (lf 1053955576194228418) (lf 7010429355525432049672) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449960523) (lf 7453376408669798318116) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288604689) (lf 131952670867568) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 139650192015486) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7010438364923710062604) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 7969885257028256448574) (lf 17114783959) (lf 17114783959))) (node (node (lf 819738705199775878) (lf 774711505353801756) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414162721943142426) (lf 1144042960293183594) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332425) (lf 7969759133148945661972) (lf 53332287332425) (lf 53332287332425)) (lf 3391773)) (node (node (lf 6375596059) (lf 125356540756068) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 8855401037858544992332) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332689952801) (lf 7453232287984164061210) (lf 53332689952801) (lf 53332689952801)) (lf 3490133))) (node (node (node (lf 684626317392527492) (lf 123157382692875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792726454291169416) (lf 1026915279751938092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968260748) (lf 7453250292487068925960) (lf 114362968260748) (lf 114362968260748)) (node (lf 925773) (lf 7674755353052736733222) (lf 925773) (lf 925773))) (node (node (lf 1812111379) (lf 116560313385044) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 125356405981256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 7453232280287582666764) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114579134) (lf 891820485338775620) (lf 17114579134) (lf 17114579134))) (node (node (lf 972865490711134356) (lf 954862087518715932) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228341807) (lf 1053962171786805338) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224275482) (lf 909808495971876884) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309863)) (node (node (lf 1008894837687255184) (lf 981896880227827788) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821735768159698950) (lf 8634085149367948017748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7969903251635556663322) (lf 6913040483) (lf 6913040483)) (lf 3342687))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1144026466813460556) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8855464092651374805076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789603) (lf 972862188887408666) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 12214919240) (lf 221195) (lf 221195)) (node (lf 96768365985928) (lf 7896125292435443646508) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436465223) (lf 7231979435594699227144) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 8191327237512327004198) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 126455918035046) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833321) (lf 954875283268862028) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761551708356) (lf 7453277316283856453644) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227907) (lf 8191327254005001420868) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 1053941279321047068) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732696719070832476190) (lf 1080989267109216356) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066907) (lf 5903651740395191353366) (lf 122610245066907) (lf 122610245066907)) (lf 3260715))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 1315106069256880132) (lf 1035951070872649824) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120437257) (lf 8855446081551400173658) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369535652) (lf 7453340377673756033056) (lf 15369535652) (lf 15369535652))) (node (node (lf 918828892453732493) (lf 1035951066443415563) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053937981860438178) (lf 8412697176895033917484) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 53331750412365) (lf 7674755336560062316552) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 909820590599782442) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 126454038577224) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 1144030865665278036) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 7969930265536739541004) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 999917871512141912) (lf 3244301) (lf 3244301))) (node (node (lf 119859250946194) (lf 954857690277511212) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033730115) (lf 1053954470104891464) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 7969759134248457289750) (lf 52232909938767) (lf 52232909938767)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 126452897726475) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 981883686356729900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99740291233317385788735498) (lf 9371999957110039068772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255433986214) (lf 972865487824945184) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1695879) (lf 94569275523116) (lf 1695879) (lf 1695879)) (node (lf 11611234445) (lf 102266796671034) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 6272559594774731063308) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 8191327243009885143088) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309060) (lf 1053962169773539418) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855784546461073558) (lf 1053965470187470944) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 7010483405318030360596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211543)) (node (node (lf 88521223348365) (lf 123157383282784) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 1053965465221333064) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699612375) (lf 972859989864153110) (lf 140202699612375) (lf 140202699612375)) (lf 3293515))) (node (node (node (lf 1630343) (lf 12215287815) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 1144014372453990444) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921869) (lf 7453160220494521352200) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 909817292064899108) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 918828892184739884) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1008908583192756282) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7305604284502109274124) (lf 14295916691) (lf 14295916691)) (node (lf 1144050110474928310) (lf 8191264200311683235902) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 84122774184073) (lf 1008898685977493532) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 1026922981836488762) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764505) (lf 7453340371076686266388) (lf 119311441764505) (lf 119311441764505)) (lf 3211553)) (node (node (lf 2214846493) (lf 1053944578661236794) (lf 2214846493) (lf 2214846493)) (node (lf 1026937276964839556) (lf 8634103159368411021388) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1585320401054597152) (lf 7674638252865355120666) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1053958872312397908) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 8855419057754612645974) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442819) (lf 7969732118148251156512) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 126456051843083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8855355984270085161004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 855758702970912776) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 792726999885283370) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 102266796441658) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328744) (lf 1026932877306921036) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761551593620) (lf 7453340366678639755276) (lf 118761551593620) (lf 118761551593620)) (node (lf 3318163) (lf 936857581124190278) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 1026920781068402716) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551833775) (lf 1144046258962284656) (lf 140200551833775) (lf 140200551833775)) (node (lf 122060489244826) (lf 7969687076654419230742) (lf 122060489244826) (lf 122060489244826)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 125905424130211) (lf 1080989266169692260) (lf 125905424130211) (lf 125905424130211)) (node (lf 57730333810761) (lf 9371981937213971415130) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 7453367399271520305184) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 1144040757645852683) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 7969930263337716285448) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974448) (lf 7969849220534656024624) (lf 1974448) (lf 1974448))) (node (node (lf 117108525703317) (lf 1008922874964869204) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170917) (lf 1035945574119817302) (lf 12148170917) (lf 12148170917)) (node (lf 135804250415303) (lf 972854492708667404) (lf 135804250415303) (lf 135804250415303)) (lf 3162383)) (node (node (lf 15944730714125) (lf 1026915284315570220) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1026937269984591944) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418591) (lf 7453340372176197894166) (lf 69825364418591) (lf 69825364418591)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 116558434197588) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855876) (lf 1053941280394788908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 120410282221763) (lf 5682227753418909384712) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 765702103586127908) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1140957193) (lf 11275534408) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 117659959459926) (lf 11611185293) (lf 11611185293)) (node (lf 1008921229322190992) (lf 7305577262904345001996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040503) (lf 7453367415764194721854) (lf 1040503) (lf 1040503))) (node (node (lf 1252047976952643590) (lf 1080987066072694880) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107989974220062870) (lf 1053967669210726500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 131953476305008) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 1080989262411497544) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144037465621479638) (lf 7231844337501482516506) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 12080701512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486285992611741450374) (lf 8633913990591875072044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 7453178234893030866952) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 7453277330577507614758) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940553) (lf 1026915283241828396) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 1080966177230815290) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 7231844329804901122060) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 8191291221909447508030) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280507017) (lf 774704902646890524) (lf 119307280507017) (lf 119307280507017)) (node (lf 1532077) (lf 125356540198984) (lf 1532077) (lf 1532077)) (node (lf 1008925627905638552) (lf 7453367392674450538516) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195173)) (node (node (lf 6509830161) (lf 117659019165768) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 9372026965513663807564) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709622460577) (lf 7969849208440028119066) (lf 123709622460577) (lf 123709622460577)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1053959971824025686) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 8486529212276024311894) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778806309) (lf 747685506053357600) (lf 6778806309) (lf 6778806309))) (node (node (lf 112709673787525) (lf 1035940071326973963) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218878664867) (lf 8486457131592242069548) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 7674728314962298044424) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 7453367404769078444074) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509587) (lf 131953610391664) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 1144026467618766924) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 7969876222341210996748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7969930299621600002122) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 8486529180390187106332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650796011694) (lf 8412679170193105797178) (lf 139650796011694) (lf 139650796011694)) (node (lf 1826911) (lf 7969714098252183502870) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 1144042959487877226) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877828) (lf 8855464099248444571744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214755541699262988326) (lf 7674755349754201849888) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 100066028355612) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 8634103141776224976940) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 972852293282758664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 7453376415266868084784) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 981902376712224854) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 1008926175378800730) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631447) (lf 675621314945531924) (lf 122609976631447) (lf 122609976631447)) (lf 3293455)) (node (node (lf 1279038238836817932) (lf 1144008874627416108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 1008923970718318664) (lf 15235342531) (lf 15235342531)) (node (lf 105785658223678075989245982) (lf 7453376400973216923670) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 1035913683047514123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114368157466630) (lf 100067101442092) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 129207314800843) (lf 7969624018563054534664) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161865) (lf 7231979450987862016036) (lf 7584161865) (lf 7584161865))) (node (node (lf 2214731785) (lf 125355601100900) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 126456052482150) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 882809987951788094) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 1080989265095950436) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371814629418) (lf 1080990366486626406) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348809) (lf 747678908983590932) (lf 53332287348809) (lf 53332287348809)) (lf 3277083)) (node (node (lf 6375612447) (lf 112162401222732) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 8412670172889455689804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 720660609754202138) (lf 1843297) (lf 1843297)) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 119858848129114) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 963864884029227052) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 720650714149552136) (lf 114912724033677) (lf 114912724033677)) (node (lf 876621) (lf 7453367402570055188518) (lf 876621) (lf 876621))) (node (node (lf 7674638256168252833928) (lf 102266662223930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 117659824472136) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 7453223273088327909388) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114775774) (lf 999903577860980798) (lf 17114775774) (lf 17114775774))) (node (node (lf 119307817394313) (lf 837768497206870044) (lf 119307817394313) (lf 119307817394313)) (node (lf 1417373) (lf 1026937275487649876) (lf 1417373) (lf 1417373)) (node (lf 1794139) (lf 7674755343157132083220) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 123705863938193) (lf 131952670539848) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 8855401042256591503444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976446263456) (lf 7453376403172240179226) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244383)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1035947772337766490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 8855473100950141190230) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909316706469) (lf 7453277327278972731424) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552835717) (lf 1008923973335646294) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 8412679162496524402732) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 7674737322161552801800) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 7674755355251759988778) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1243039678052057092) (lf 116558433779784) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12148170915) (lf 1026937275353432148) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 7969903243938975268876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 8191327260602071187536) (lf 3293449) (lf 3293449))) (node (node (lf 102265051635858) (lf 100067102228524) (lf 102265051635858) (lf 102265051635858)) (node (lf 401441) (lf 9371972912422530613306) (lf 401441) (lf 401441)) (node (lf 53332690034719) (lf 7969732112650693017622) (lf 53332690034719) (lf 53332690034719)) (lf 3244351))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 98967589814316) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 8634112179761805312100) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255434215622) (lf 909815093041643552) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 1187975) (lf 1026906487148806172) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8855473077860397006892) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 5682263784414951669772) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 8191264192615101841456) (lf 2023651) (lf 2023651))) (node (node (lf 7822122132367603810436) (lf 1080981568514555990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 1080983769416859738) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 7305604288900155785236) (lf 135804653068439) (lf 135804653068439)) (lf 3227925)) (node (node (lf 10805813403) (lf 112162267005004) (lf 10805813403) (lf 10805813403)) (node (lf 46734143692867) (lf 1026940568519524424) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025162959) (lf 7969903249436533407766) (lf 123710025162959) (lf 123710025162959)) (lf 3162443))) (node (node (node (lf 581639) (lf 131952670539783) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 1026920782142144556) (lf 127004935774371) (lf 127004935774371)) (node (lf 1053962173398221003) (lf 7453151213295266594824) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449960491) (lf 7969885242734605287460) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436088337) (lf 139649252262014) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 102266661568570) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 7453160222693544607756) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 8191246185913173721150) (lf 17114783927) (lf 17114783927))) (node (node (lf 963853893275631750) (lf 98967322066972) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325099) (lf 1144046258828066928) (lf 12819325099) (lf 12819325099)) (node (lf 6510288981) (lf 765693307493105684) (lf 6510288981) (lf 6510288981)) (lf 3440925)) (node (node (lf 4228112407) (lf 128655075639402) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 8412697194487219961932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332287299617) (lf 7969741122048971030554) (lf 53332287299617) (lf 53332287299617)) (lf 3539285))) (node (node (node (lf 756683911430455428) (lf 126455917895782) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002340) (lf 1035922479140896812) (lf 96768366002340) (lf 96768366002340)) (node (lf 112713499443340) (lf 7010555456314998652936) (lf 112713499443340) (lf 112713499443340)) (node (lf 925741) (lf 7969903258232626429990) (lf 925741) (lf 925741))) (node (node (lf 1812127763) (lf 117659825012822) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 126455917625416) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530437) (lf 7969741114352389636108) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204243140798) (lf 7674755369545411149892) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 972861642219094152) (lf 981883685282988060) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341791) (lf 1144034164334379098) (lf 4228341791) (lf 4228341791)) (node (lf 1558297154224209946) (lf 7969930269934786052116) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326247)) (node (node (lf 123156108116120) (lf 1026932876501614668) (lf 123156108116120) (lf 123156108116120)) (node (lf 127007486173379) (lf 8855446078252865290324) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181492323) (lf 909811794104107034) (lf 7181492323) (lf 7181492323)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p38729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430e3d78716a18306a40fd50bf8752427a811d023017942f616e8fea985f03d485c4bc3985e0fc45e150bb8f621f0641b87c0a1730ba4065406f80b202f439788350e2e01bc00282548f670c2406545b78dde16da399c0bd0e5e1ccc41a88250e2e1ecc036800707e942de03282eb019542d60ed8087216703fc0a950b1852a003c0c850af805e024a84ec0d9091a4272855c48500b20ea485550ad80b242ae20d83f6a14b429405e50a98f9612e2853c4c901954296399904d00dd1c3602c803304121c3414a47398e7202f2851c6ef070d428602c814ca13f198c223509d88421c2602c87089fdb1cbc05e42559fda0952849d0930179426e02c803300d542661d58404a12f035c16b9002a12b177425e500380b240ac3fd877d04a6003c0029002a057016438f874d2055408e8118258a1271cd43d0c81d0f41424607f81d901120d540c89085204e1d52803c015017a401c382508f8ff61e22846c0630a5a057a3d6c8250f591ee63d187b88eeb1dd405e508b841e0912398c73101793d7605e84bd1eba1cba844c20d0489421e8268726a10b03fc0a5428d86aa0a32841c4dd0b3215f27f1c0651fc542061768394a0ff0224146507d85d60c3283dc83f0f2f20e43cb5079903a1e1a83bc28f20eb023c839c7890ff61caa838c0e705960c32837c0e70596412a836c56116011c3e38787d28e1b1e2400a87fb0e191c4e38987dc9fc70bac7f1506b89aa178a3f5c8390fd520ae416882a8e6f1cdc05e50698fce201c42147d790721f5a833c261069141961328348a0c7131435950618dae168437a483d81ca405a41dc83d10763f1282fc16b0101417602280808e23038c388505b81d607ea82cc28f0f0702f48038782a0af20d43c05055841618c412d5053904a1de2828c769209b209438d502580ba41320a9c05b017a40940a94795907a1e52827c0f30bde080a3c6c7830f1a0bf2826c03100d51c9641b87249fd33fa417e47158e2a20ec37a504b809a028281dc08900ba082c81d828f0eee412641b8782a047408c3bc504780ba40ea80ec1d1035a02f404887758e5e20d4391471180860282387c0bd0e221ce2381c7750efa1c0c38787170f6e4072822c73301791c2605e872f0e661c0c38487170f66407680e806ea08720943d950418ba2150a81fc77d0ff61eda81ec4a10ba940ee1058254a073071c0fd5037875214641fe5035805e033c7f34f7f808a3dfa819c0ff204140c60238f4ea05f016c06c902d817a1cbc39987030e121c5c3a4902b80d6000c0a5478d906e1e32814c4990195408681080bca04f20943a450258e92408e4128732a0431cd480fcf7b02951e463878790a03b001c1fb501b8af2288280cc68f1499405e0e38fe48e8b20d43a2501580b600cc06b8fe780d602f47f38716a02720743ab4fff9ffe1dd2808c1d90295403e030807ca01b20d43ba500b80c201ea804c8370ea51ebe41a87aea00f20dc3985005820205723a5c74b103a1dea801c14b00d640063a28fff906a1c5a7fec8370e793fee0218ff982d601f27fbc2091feb00f41114ff38e1e1df27f8c3951fdf0bcc1a64815907220527f6c77d017a1c3c39b424f85e20aa2123c2470036093a7f5c20b04a53fa605e878b1fcf20d43974fe5809602827f1c20d04d9020603080809fc30194179820d04dd3f7e2cb85f49fbb1b3c3798f3b9e761baa7edc01d005209127ecc0491e9d3f5e25284789fab128c2ea4fd3894617c27e8c5630962195c7ce4fcf842e086436547138e2620c27e6c15906993f2e04c84809f931b4432886ea9f8f062c0d94fc58d9e1bd27e1c0f304013f0636c83f10a353efe1ca80c90ba53ef6108802a9f77178c26c88031f731f6427d4fb789c2159c7dac12f0a113ece26486b28fb320b43ec4fb18faa1fa641e87e89f5f1fa441e88269f5b03c41864fab8a361f543f0c83d0fc13ea63658fa7804a009c3094fa585e20a927d1c2ef054d3e861ea84789f3f114c23c4f9d8dd63e6e2f084d5905620b440144cd899a030c26a4f998aa63e5e26c84f89f2b006401383de9f27083c16182a49f2314f429a81129f1f0184076827b00f50cce199810502793d6e1d98f5a9f1b127c1d984609f17040409e4f899f1232bc20c8ca09f133e0c659841d193d3e1e17e8775106a1e2a7c2c4a30a7a17320fec0c303f93e0e217841719493e0603384070dc210127bfc06101d605c403e4f7d8f6a3dee40e874a9ef3031c01542118422084c36545458dc21514033849f080d3dde033849f08093dd625084609ecf01840798f669ee703ac0b581fa9ee3041c2794f6f8d7e1b142a34f6d893a17327b5c027075e0ec40a283330d953da607580611ecf05dc03e47f3906a1fca7b2c0bf04013d8e2f6849d09a53d8603080ed04f601fa7afc0f106213d7641a87ca9eb7127c22d454b8a961b042a24f598476189a7abc5470a8a1b847aa4f47875a3d1a7aac49b1ea7019c1d584069ea3126c2694f4f80c203bc03f4f4d8bda12742e84f4b80c2126c2034f4980c203bc03e4f4788e23d1624c845a9e87126c2024f41848608cc0154f3f842a0a92404c83910113cf636486c104ca0d3279dc8271e7320f441d4f37822206825ffcf3717fe155460a4f378ab2157c5fb4f3589ca139c0154f33842a0bbc1394f318b3213742bd4f2f8aae12b4796c3f1086d) (ReplayFast.packedGroup 6 0xd541059097852a40fe3c2834fa0a6094a1a3c3470d860d3a3bec77d07323a4a80fd03f07ed1df602180e31ff242543be8daf203e37b284ad0e71ce502f602c80bc8b4f078c2d3478985be1e223bac0850ee941de02e8254a0470174811501d81a240727b5c0531ed541d6022900e8e1b0224386505581164272381c05f0e0540560e990148a8b15142a3503b85be43aa3cfc05d0f3d0a36044828ca06f122484a4fed8116427a7c1c08b217d16de24b85b690730b8c85a483780be415241ac48f206d20b60e990de904b019c867482383a64282410c1d3212d207e24390ac903b0214857481785ba40ea409c4311f0501ae02c806a80e30164038406d80b201b2039c05900e50646043819084a701741294093810a024a149c08905250a3e044828e8327021c0c94197810e065a1fcc05f07f10fde02f83f6811f021404744438116110a1fac05f07e90ff602f83fc87f7017c1fd4195810e065212bc05d04ad096602e8258829b016c0a6414f80b6053a0a8c05b02a1052e02d814a8883022c220444581161112048c085012102560428094852b022414a44478116111a03dc06300f51f8e41687e28ebb20e43ae4707904a1c1a407c825101d1dc641287708e7f209439f4807906a3fb2380c8350e011efe41a88168f5320d43df47a78f521e9a3cec7a90f391d8e3d48762900b201c40247ef900e1fba3f3c8070fcd1f7640387dc8ec3201c3b0480b9046202a3dec8230f791e8e3d1882090231e8c40947fd8f461ff23e9c7a30fa51fee3fd881e8ff31fec40847738ff61dca3d5c81d0ff11dae40e876a8e0b20dc382476f906e1eaa385c8370edd005638580148e0f1c1c00a47058e0a0052380c7010029409602e90bca02303fc02d9010866701441994f4380ce3d0a7a8c0ef1ea13d8e0798f6284db0194136427380ca09ca137c06504dd09c60328270880f019c203415d80c605720b0c06302c1058e031816281070184041415f80c6057a204c0670811102e033840a880b019c2024f7787663dda7b4c0491ed13cce0328f329ff7071c0b891008e93010c071900e80fb1d2403e8ffb1ce51e0606e87809ff73ab487a8e93041637b40438ead05ae40146b38ffb1a1e034c1598037035e41da7fdd0051ace37b43a88c8b1d5a3fec749473d906e1cf408d4ffb81b21e06105808705ae409438b88350f020ad4147475181ca0a460318ffa80fb1d2403e8751220e0a4480b907521de43c2876cd1f0a62346283ac08705b239b463d8e1319fa0d5406c81ad005e0acc83a429196fe401416c8089052235046ee8c6f19d2082c159828f0e371e14412871b22090a46044900505b2076c1aa8291041643b2884cc5f035e3152148c08919fa355415980fd035e0a443ab8190a00b018c0b290048ea31d44883cde51cde42c67458779810e0d54171820b0ef11d463a88b7ea133183c01547518ea243ec8584779852a1e1441287788ea3022416c807d0e921d44105910302ca42644128785052a0d546378d41220a3fae7ff8fea8ef31de47f5c05d1fd5441606c9024a207072c880c0e503f51d46072808905b201f43a48c7b1bba016406c81db06aa44040b28d55006203f40358717106a1d443c081910352412a880c35503b60394031815d01f204046aa803101b2016404481fb035206443aa88250e3601aa87bc0e5059e028203ec74900fa379487b8e6ea1ff018c0b5815ca1ef3a2c171820b16fa018c0b58f7302ba06a407c90ea80fb1d2487b90ff00fa43c287fc07d21f543f687e81ad0356334287eccf3035e35323c4c08906aa0a543c487fb0e5643ac001808ea1f743bc80b50c1851e1e243fd872b2182023a87cc2b3056233da875c08903b60d548758190a1ef01f4858c39d1c251d4e044876b0ece207441b87870ea642c203ec06302d6057400c807ca0eb41d4148407d80c605ac075807c8e931d247398ead1bda3a4c80f8daea1eb0e7c713501f81fe076416b805d1fd6407c3bd4749873237947378e8b1b56021c1aa82e304160a543c288250e924212879cf7f1aa943c61ce8e188efb43bc6c681df05b21df480bc39d1ba51df6105808900ba038c7f5877d0ef21fec412874d0f0a052c14780fb055e405c6a050ef8416022416c835521db0a543c2882521331de402e82d91fd542160ed805d21093db62f68f6c817b036403580351d9e01cc15780a508c611dc77180bd083610c47738ed91dca019c25185290e5f01ac01a90991d9d02f605e84890bba1cbc41a87cb05f212ea849c01f004e101a825c089052a0a4410482af209639222d3c5a90b4e424c1c3440d80ce1032875c757052943a62e885d320f313a42c94757a0f21d5a873c3991cdd439606c9002a1c707648014b7f87323a2a3cfc2e303b60d547f583870ef220943cf4b7d87320e6c70f4b6396fa16445bf838116c60dac363866e96fb16445be47c98f461f227c7c0471f1d01ee022807aa1c320d43a850df81f6052a86ec02707c901fe030807ea1b7040c0154f61808e3d8286cc1550225435e10682488f071e0c14a50d580923d2212dc05d04b5434e075900e817b038424480bca1a3018486847358e6a02f2868c56900f9424602e9090a19f03d4866c49b0195432e07a90c9893a032a3bac77501253fe60318ff880f7059c03d4741903a1d02863c6a7097143164d08381136d)) (q (ReplayFast.packedGroup 6 0x81c7fe870b0e0a047c1e182268953039416b90e31b4a021c02e80bd02ca356c07e91050e2e43844038483217e3a7c7538497092a3a8c74c85ed0a7a446c2e640bd895202f488087191ab606a47fe80fd0062046a7fcc2b51bc23fe46808ffb005a01140238d5b1c9603f40d782bd011e046c39f87269ff70ad47fc8d011bc2434c0b581711b4a3fec6ad5161a022433e3a582589ff700dc0d780fd20221cf639e87469ff303ac81582b51bc20b5c5bfc0431ff207645bf4ff99ff6356c07e80431ff20964753862d1d493fe6075877b1ef6052c5bfcff91b490ad6815820b05ae2dfc1cf82b4a163059c80742b5856a33a46e990b118de433c8b050b19ff6350485891618e5e37628afc53d081544fe025913ea0a310c42ef807320a207c28aec4a30809456e78e84971e31443615b910ca05737748158e6ca2b314f4202515781d20b74105805d005a00d475a8477014a0abc14788170f0a4124314904d0e623d5403983ef1d6d45567bd8014a2a7126c267511ba23608028a8c3ab0a5210128a7c3ab07bd453601483e0a29710c40395149842209227c3c2d70c5a1a947c3825aa28f14640a650ed89163b0a860c62d1d8542a640390a8a17f122c75342b5873e0ad238dc3ab08190be615780a4856b40ac10582d505f2036438d82b5217e33ca15ac71b05f2036481582d5056a03cc876913b0e2e01ac860802f02ca44ba876c0d904160b548a3914500d601cc017912f1a3a0404218841b21da057a8a3c2d51fd6430289dc20b2285430606c910500d600bc66842b58e360be406c902b04160b5403e82b52182059489790bf856600bc85f50c18416430406c90cf19ee0144897900502020d0c19d815f204a3fcc38f806b00e600d468a90e92276347c29385050d96187c1f1513b886a348a89ac4350866347c2f78d1c856b0be4815913b223e0ad489a513d8a7a103289ac20b05aa205c14786290f0a413489a513b8e360be4815820b218233448128ff30e3e4412860c0d905aa0224159802f2181446e2bb81a903251c6e38d82f901b240ac89d913d2235451638b9143a01a094a89ec0e91c6e40947f9871f2279446e8678e0d009a446c8a0c2af227f0734050513d80e610cc71e475783221d5c14a513b8e360be4815820b05aa3534882871720ae0ad4147471b85f21c6c815513984220932881d04d00d91c6e881872f0e3544d6882913502da34ca89bc4771aed44d606c910500e644d46bc8431083e35dc7aa8d728e37433c88f8d9d02ca0ad438d513581b2441403580351add1c6e06c820b05aa442c147871b1aa144763958392a1f318bc243907685f340ac17c80cd01a644746798c5521f2011c7fc912ea2670e941fb50f984160b5487c8b7ca2631a6c6564dbda23e36f2395c6dd0ded0be6815820b05aa447417c8b7f19e50be610582d505f22dfc62a42f99efe03ac17c8047201e05ac89782b30e5544be88f8cde8e57082c16a828f211e1cac88f8d3319be00dc0d7808e85f3082c87c878d04160b5417c8b7ca25b00dc047511da0564474025912d18e6038c8078167225144b607281c703f605c40b2912ba23e319a88ed02b223a31cc3a4911f1b2a05bc71c86e91c791e3616a878d051d44a688f8d94a23b447462f90b10e5e31e2893c1cb0141447688e9125855e072c38851239e9636da890cd33223f40943a59010a23b40ac88dc20b05aa2df288cc043201d445e071807ea22b0d4c1c8511387560f82888c0e9221f11dc052510b841200cc85f502ba056442a886c0390412023c839828ea2170e7c70950f5855e06a4388502ba05633f415990f519fa355401b80d3220f06bc04787270e7e43ee07e811aa1ef011c86950f599fa034c15982d51efe31ec017806b0e321c7c3928791012619f417e50f1811e42f439350efa00201aa875c771044543a61d883af0d95437e030816b1b42016c0ec90111ef61cd424180cb071e3a1424b848b1d0239f42f690e8a05740ac6aa90b121bd40ae16a883d1ff602f41578c7b02ca03646d081d9205640448478f7b051e1c74002806aa1cf01ac8009010a1bf1cbc72450cf81b20b5401982b1041242fe1478785217b413403550b58dba170437b50b185aa0ac4857c03d213f08241478223212b1dc43c2407da12a01f484f478985761e2284bc355212d402e0758171008a402a850c1af21591df640285e080fb01f43be503f81e6133a80bc1a9035e356c0b290168f03011c807407da12a0b5c03e820b0f0233a45bfc2b316fb40fc147478184160b5c81f87809043414c8124781852a0a3c1aa82b31a1d01f684a909f00fa1df65bf8e928ed7392c397c04d039643da254d1051ab602f60e3910080fb425416b877d00ba01f4044820b16fa43ec6458ded1c4e036441081d10f0240946d78d670eee1dec7f9806320921dac38f8737051e120c1588e59017a05640b480730e5e3b9420f8ed8817b012c80b81a901b202f403981f101d212a4771501782020ccc756c15f0dca0d225bec20b05ae2df464590250eee3fcc824871f051e0abc41e91051acd2df610582d7204a1ddc7f990490e3e0a541478355055e31bc41e91051a811df63be901716fa3ab280bc77d212a405c70c839d1d25405e85090171bd942b607e903aa143082c16b90250eee412414a835521e91df684a877d213f3ab48588de4a13b) (q (ReplayFast.packedGroup 6 0xcc14980af213e0abc141830c852701ac38c8ffd0526071c87d8d548783039c63d83c1038e355407e803120761c3410487551c92413402682cb00d601c405280db1cfa11dc73b842d1d051c361aa81db03210f0e01d80e700fa31ec7368ddd035241bc7248033078239cc17682010bae0a4c05780ad0162036c73e88250bda17bc73c8e811cfe107c28980710e2e415c3f98ec320950a4e0fd80330412016403582931aaa05948738da085271c643858ffd0e2e021c07e87010446089c08f82af07860a4a1e0cc7b20de392401980e705be0d548258785209a01c4640904b0f0a1dc4019820901fa427c3868227055e0f04149c0a1009e39da03ecddd1cda01f4709829319fa00ec73780d1035a082401c82b7011e43ac393429380763774736807d1c260e6c73981d100c225847fc8e4904123a2c05780b101be39f48198e810526387c0b381751b4239fc07f8515029a1d1c824828f055e41c60e687109c3f3fe47248209008603b46ee8d5501fa00f408d909f0e860abc3b980a5044e11dc70f8e76852706a40d587111aaa0abc0b381751b420a4c73f503385da432a745cff91c92341c7454ff985da36aa745c2ed01da018415c8d5502ce36847608e8a857300f415c909e852703fc0e885150bb605343a3874f20921ff41498ec3831616c2760c48301953aee104828f212a0892745c1d11bcb021c02d903293a703b4807407d807639b46ee807d13a633f46f281711aaa3a2c0578e6f1d6f00dc8af4e8b835e341c8868e6f9ec239226f2c0ed1f1e07ec72481a9041200e415b8de5015e03541478e7d0f0a43543b88e77044a387e30d8e829bcb341c88649d385da03b44b081711aaa274c0578d631c9236ae13d90709ac700f4892909e93a7274c683c2e11d09274e6ee816b1b4203fc0ec805b00c2032c24180870e6a437c39b90130722423c1a98d6320952586076911880fb39b46ee803b1ce60d5403e8cfd1a0e392413d80472016417c6aa8347035e274c1b889609a0f082485090f280fb377473981db1cda0d5401d8d0702d605c46d08d5501fe052c03e87471c9240248378d6383520642683ce6d1bba39cc01d8f8f1c9201f4640cd55017b0b3441e407d84120b7c07e803d207643d484f403b817a37947458e6f05ba01f401d8c81223e36ac6b18e1f01ae3adc683802f1fd601aa75bc0d703a2021c16e805d1d823adc7fc88070e2e01ac039915708363aea760c0d703a2021c16e805d21da3aec8ab806b1d861c5c7608806a1db035c0e8808705ba0174876873722df3fcc8124ebf8202058a6b1ce8b223e36ac16e8ebf019a02c406d80cf1d76341c7618d631d6e3ad63188817208e1dfc3d1867f0d31358e7618e8b0416021c16e805d1d6a18a440b9047055e1ddc3bf883d20921e8c6b182950d3e03f401883530dda1c141d181cb1e8607ec0ac83929d6b126c7aa840708163ad41db83b50a8214c433886cb1d7a0cec21590051ac6142c8b6c4f717613afe75f8d0722d700bc8b4c06b22cf1c5c8b2d00d204943e602a83de9d7f082c16e805d21f218a48b28ebf21a63b0c3188eb6a2cb021c0ee9165092e3b0a8b2c731100e412438b828f00d60abc018883d1ac543e616e8817208e0abc7f9883d0e3e358c860c03100d53b0616e80b9092e455c75f806b21a61c5c3148765a01a411a01dc0bd0076387c7378e8b1bca447c6d58765019a03446838043201e05bc75e86e91d8140ae31484068ecb39bc6f2911f1b56387c0e880870eca059c6b180fd02ce358c10582dd1d8243048158ff91d6d43068609076a057082c16e805d21da3aec76184971d7e434c29e86291e86411c1d183ab0eee1c1401f8eb49ff3125476147659cde379488f8dab1c3e0744105808705ba01743a48d07035a40ac80780c301de3aec760876521f23ada3b2d1051ff214f429888071d7e3af43b285db03e144160af802708093946392876696ff011c03f403b81d602f47458e6f05ba379488f8dab02d644145bf8d0701aa3aec86a8eb50076403c0238e5122bf0adc84f5105817a3a2c7378de5223e36ac0b580eb05ba2dfc683900f205701140238d631ca206bc8864ff9890e122475b853d1d7d2dfe05e8e8b1cde379488f87511b55046e01e811a856b43a41f140bd856a02f41cf8e1885f311dc17c40bda0560ad46f082d7017a033406980d91a022dfc63e44a98c5a3a9a05ed02b056a378416b8ff918fa438c6d280bd1a0200bc03587191ffa12a405c81dd1d46457c0b28d5b01fa44128b1c3ab0809457e63e802f00d61c647fe8717201a1ebc16b90e31b4a094c009800f22be356c080815f211a144429e8ea11d32107c1fa515f98fa00bc882c1af023512a663e802f00d61c6439282d721c6369425481651ab606bc7b6c0910d0a023a254c05d05ae021c63e802f00d61c5c4038483201a43848718da504a6096400786290952057c0138101081a356c74c81af090e124c0c98e9f1d4615dc7b644a989523a8c24b8ea6895314f474c862f1d4902f615a902b05ae37847fc8c7d21c6369403e84a903ba3a8c75380bd02ca356c8828717201a096431486311d32128c29e840d004e0edc1da816306860cec365513d894644f288dc2d70c5a1a9434c40bd817a31f2869c4a322bd42fe301866e9ff7021c02e802d00960134027806b1ab6392c74b871901fa) (ReplayFast.packedGroup 6 0x1ac38b900d208e3bac3168ee887df0b74044805d0f0a412482690530e6201ac0399047090600d401783ef0c5234547a98d188e4700ec03e819505ba1c8c1f98755227e359a3aac03122d11c8e16e820b011201741aa8755052a06a43c2904920de41348298731213601ac0399047090600d41f786291cb63d4c72e43f3855e0b2c8858e58832b01f401d819507e631bc39180b901da0b741058dff1956411c3168e0099570bb43bb877f20921e8c14a828f06a60abc1ca83110dda1a8434d8e008e4703b46fb43f387e603b407880f518e6329c0e8834f091632b21f9c3f3223e319c0318722992b018c67e496b82ca07260e481fa8e470bb416e80cb09060d3c0ee8cab094632b464e8631102e411c157877f06221e8c350869889ef0b740d481fb02ca05b462f9109195203f48378c79007a44ec84f873b055e047c05084f7009e32521f9c2dd07e602343918e1f1ce6443403d8e491c1901ee13d807b039e19b44b54e73811a0b7410581ad21fa01ec13d8e0d00720adc89d876d0445387e39182dd1c3e44347394e778c061882739cf611cdf447c6ce4e1f835a44a2391c2ed05ba1c8c0b58f73040606a43a9910d1c3d39b61bb830c9c3f3e3c03082ed0196120c2e1834f03ba3992391c2ed05ba44ec3918e1f221a447c6ce827b20160c3469982af2259387e0d481af03f605c489043f387e6387a724c1d11bed38f602290b09c3f018417680cb09060b746fb81d103ba38ec81984a31c7e38dc7198631208e1dfc3d186990d4638f26fbc06105da33f60658483069d1d460e881d91b290fce03082ed07e605ac7b982030ea21d4c06584830b860d3c0ee8d208ea70dc41ca434f85ba082c044805d069e41121f9c2dd07e606a488f8cdf038e1cbc6998d9d0e1b03f4253c11b22761cea1f9c2ed05ba07ec0b883f319be34cc83787111b3a0abc85743f385ba082c02e81d9225e0184044871101960abc2419058832b01f416e820b0112017401d819501da039c07880f518de322c6398c550b4e329c1aa81ad0ea61d5c14a870d03e2000c82487230e62129c048419580fa00ec0ca8ded18de0fcc3c1c39b1ba51cf602e882d007a03ec39e43f385ba1e0c0d4878919d20fcc8868d8d1bb205ac7c747898352010c0e38d410f1236340b58f8f1bb240946ff87771ffa046c07c86e902be080c8688dfc8f13071c6a081df0f0f03ec0a5916f0e991e0e16e820b18f633a41f98d8d02d63e3c3c143f385ba082c0ef83f31a82402c13d8783a04a37643bb82b720920a3a1f9c2dd0416022402e803701f6052c3a3874d1ef61c147f987350746096c24183f30c52101c6fb419580fa082c01d81950f061e1c67e8789191533f616e910d19fa3d8472c4cfd85ba443410590a1212233f46ee81671f1e0e6c7064787811a0b7410581ad21fa31cc7138355052a1e148138771210a36540b38f8f1c1a00e415b82228f070b74105808900ba1d943c18c8b06aa076c14a87850f0e412482987a10e62096c1c3869519591e0e16e910d0ef2396413d804720be384a3b2c08d05ba082c0d48293191644241aa82950f0a409c8428c6702ca07ea149c779223e3dcc6d7419580fa0b74105808900ba0a4c3c185a70eca322c639835521221d4c14a8c6703e21e1c82485d720261cc40ca85770b3632ac7c28c9d092a32b23b2c7651a1e0e6c679476580fa00ec0218e1f21621de477587791ace03f4021807f05ba09ec3b24e1f8ef2384e88f8dae9bbb0e6c6a64cfd873636523c1c29300fa082c3c18c8b18aa40ec84880fd18ce317c41cc16520711e0e03e82dd04161e0c84b8d0e8f07072c67e47659cb23ba408d862d0eca1cea39fc0fd0e7e409c08d87831cb209ec82f429380fa0a4c41c8da199160e6c639483985ba082c41c81a918f52df610582dd16f90a4e14981a900fa0b74105808900ba33f4645835503b60a543c29049204e1cc4842848318ce355603180ca99fb01f416e820b18f6343c1aa82950f0a409c8428f7319bd31ee16e820b0e222d8e1578b7c8f0740446d74293835201f401d82930f06315416685148f070b7410587831073343c87e8355008a0a543c29027210a42c466f4783835233f22d3c1db03a2389a28ac1a90e220284639804b0356317a149c2dd0416022402e8201052617b428a8c8b195a32ac1aa81db092e1e0a28ac03b040217b437e82dd011201747b9834719fa343c6928d2119be0d545b184970b4e20e2149c03b01120a4c63d8cfd191614546564cfd8e22010c17f807e852700ec68e82cd052531ee0448d0f1a4a14561aa81db09161e0a149cca70e22347203ec03b1cda01f41498cfd1bba31ec28a80cf005e341c38c87250576023a683c0cf005e01aa28ac0cf005e016404381a9035a06bc7098d5501e208040fd817302ca39fc6d081d901fe01ac38b904d0e8a053428a8e810bda3a1473e848b05c24112640c30d12c3032426747f385920c321e1c5ed04010a4e01d80e700fa31ec6ee8e6d0526384c06b83c30eaa39cc17687f3006600c47248d55039a41ba3f9c0d703a20164043806b0e2e41343a287f3202236823f9c0630196120c68390448eab1c3438b806b0006001481d470d86aa0b7c87090570e1a003c14a43c381ce06a40d58d5500960f0616680a0852700ec073807d18f639b46ee83c3078239cc176872f1c92)))) (q (q (ReplayFast.packedGroup 6 0xbb410580b1015e07340b58f731f1e1d4c37683771ebe1a8481287770efe41243d1828f0d36349415b8e66839b02bc897911f1a663adc7b08d9c838f0bb405880af019a071c62f81cd18e6037c6538825195a3ad464e4291816202bc066878510320a3c15783110d4244c20e6c72f18f244ec88f873b18ce13dc1f741c7819a02bc0e382ed04160a446aa829301be07342538b630953010c17680a509820c42253c0af1aee3fe43868e60839b0bb40668515035607341578825102e35f43188d72852735347fc80fd1c1a00f484f82af0a2a129a148c20b015602bc02e912901be36f47b08e6f0522447c6998dc107de03f401e873b201a1c0482383a30c5218bc8914291a23e0a420e6c1ab01be35da0e3c1cb1c790636048807d038e06340e6873e831b071c0c6807d0122368402580cd039a447c8588dae839b082c0579096838f063401d807d012202bc0e38741015e05c47c7909d1a1e396477480d500720adc75d8ee30c36435476741c7838e0a4c3a0418d80fa082c04880ab015e033401d818d095207343a187511ace389c07e80df1dc63d8472c80430416017401e909f02360abc39d80a5201a1c0423b904707463b3c3148f4b074a3b623a8c20b207603f46ee47438e4603f481d873f9a1e034471347239a9a034466841cd80fa082c01d8091019a02bc0c684a90e4607340b58f8f213a359c6878eb71cb107360e68e128e47082c02187791ace1cfc3c29125051d12a664590ad18bd073610590910e4506360d48741039a1d940c6827b008e41bc82f912e839b082c84b81cc831b1d040d48765031a3dcc25447418416425c64544a99cde44ac897803d0e220f06157909e852336540d58d32839b359c0d58e26831b0a4c62f409180fa00ec0c6809105221d040e68d01005e01ac38c87251ed907362548d5b039a0f023a0c4a91ab637840d483c11a0200bc0d6806b1c321c5c07881fb0e8a05943a143c19bc2039c7fd83c089533784018806b0e321c9425487411eda34023a0cde1006201ac38c8ffd09520fbc72587170e8a40446d2904d05da021c02e80e70e5e355470c848303a21fcc82244a9806201ac38c870b035206bc68080e71ff641bc0508e4b055e081c1114291812206346f0807d00763a9474982e3032a392c8718da50522356c2548d01005e01ac38c87251eda06b470c9017200912a617181951c960b2c41e8e1e85230b8c018806b0e2e40342548258832b081c8a2909a8123063403e803b0ea20bb463e80ed1bc206546808091061a0a443a04743a02236923a0c37706e6257a148c1af035a356c8058e18812303b413d8e4b1d4a0a446d28e3b0072081c043805d01fa06bc1f7873b0e861d0438087730e520e8c11380910c2a186c2318e9700920f82148c27b1c96081c64a419598fa03b46f0819503a2076470c82911b49065663e8ff91c96010c17680ed1b56355472481950906021c02e80fd02361cec3f988069c9306a471ec2cd0e2136ae63e8ff91c96081c6d28c95a0221d347f982530fe70b947534751831a3a4c01d8c7d01da378403e87511b563254725827b0fe532560ed82e301da325271dce3d1ab536ae0c68d011d2601f401d8de101923a9c6d58e4b1bee387e1cd8e189bef011c13d905f068e19b44ef4dab83b60b8c043805d040e00e412987770ef63fcc7bd8737210a122c24b84951b4a3a7c7518e990a7a44147a181670746356c07e87048ea331f474980ed1bc21d446fb8dab1c9537de0ed82e3192b0184043805d040e094c7f98ec10e6d1d4663e875112d73d8472547519d4e032463e804303b60b8c076808700ba081c12987770ef63fcc7fe8f7b0e6e421424b84951b4a3a8c74c853d220a01fc0b5816705fe356c28a83ef81fa046a0cad0b11ab5063603e803b032a0fbc0c6875119d200bc16e820b00d61c5c82b82bb051d1d460c691650e2e426c0358dd9006241bc0e68d40831b32540ee81d105ba082c044805d1bee25ac3a88cf31c7600bc0358717201a415c82382950c52063438083a31c7e18c489e8e329c03128c206496b92d637de64a81d903ba0b746bd8df722761c5c039875500c6387c8198e011bfd387e3978e649c03039c1768433083637046aa872f1cca128c72e4dff8e5e39826fbc0e703ba074405c82ed05ba1d4471d80631aaa40cc2518e3f1c6e38cc318841b0e06411a6bdc2dd1fd6426a68cc48b1a49325664a82dd1fd601ac0398035005e34548978cfd9a46108421a84331a32347c68e83ab0a623d0a4b5c2dd01e244ec38b806b005e00c4897896b19a132568b38c9499bf0bb41c84c95a13601ac039802d006a00c40738c9520de0b2c05281cd1af635bc2199136992b039c1768c951cdd1d563978e6e8b4f17b410143ef832a0fbc03e85a722d633a22d3cded0f060b7410590250eee3fcc824871f051e01ac1578031107a35021f9c6dd0b821bea1f7c19500fa0b74044805d00760fcc07380f101ea169c1f78d0f1c4e3b8c01781ad223e1d54828806b1b5e359c7728717020205a4846880709123b9a1f7c5a705ba082c1aa83ef052932ae39087d309791c8e66f90a11a650fce0ca807d00761c8c0ed83f322d6343a1f9c1db0b4e0b7410583f3107a359c07e803100d61c5c38c90571ffa0a540c3811b0e5e3962391c07d032a0b74105872307de0a541aa8d0f005e) (ReplayFast.packedGroup 6 0x165c2ce85a1114a228427480ab10521d743cb87d7036e13ec42b86bd06ba02d641c858e8157157c08a8309115e1b3c055800d000202d404380850dd618640db88570386163a354c2f1072918663af87d909fa1aa42368619084a12e41e6876f0f9904de09b850c92d7181c302802a9073066c44847f189c61632184c309115a1e7633f878990ca1e1e1b9888086131e244538309112e160e26286ac871b0c043d943098f12229c3c3884706121afc33b868511562194335829905821e0c35943098df20dec3c488a70b86160c3f8879d108e021c044835b11220e343c180cb0d660c2434288648b071e244538787010e022c2cb85bd0b82229445084dd0b051e6e448837110ad1e1e3c386f68f131e1c04380890fe6215c41c88910df20dec1ad879b0ec21e2241cc787107222a41b788650cf222ac301866b06be1be241cc68306de2192410c6030c451fce1ba88808f13021c04287848f0f1b7c447478583da06d23c1c49d0996032a3bcc4db0b011dae02e87b720863fcc822800b04b51d9607280ca8eaf00641224755809e028a1c3c355070d1d4e22f8461075a12023a8c75303b21d423a9c7531b1607846f8475383be076c0f18d90878703cc1e1475183ba076c6d944a98752108438641f7894614d4254858703ee173239dc73b18fe0b9c642474381e643223a0c05b0a3220d47be814c8e7f00d406c842d00d91cf630486688e770b6c16c8c908e4700d420a870d87ee1c1e861806c8e0b010c05145158b8a13a42c644f78212067a254c5871e6d0fbe351862b0d310fb636e86f88783023c72881f085f313a42dc858c857305740b1852d030506ee08181bb033d0a4e0cf81a302221632148c2b104121e32111c5110b6907363089098838f184c365411f85da0c4208dc391017b1b7c37b40918b8217c203ec0f103f501ee1db83b50d9500ee01d807d01220334057807b023631f406b80db019e386474f8d01017a37843b58d5b0062081c08f82ed104a3a6475284210c5e01c40c6cfff04b5047e1038d5b006203f4749818d1b4a094c3bb8ff31ffa1c7c1f7811f00e206a42b081fb02da3a820c6d0850e96094a08dc07b012202bc03e803b023638640c680d1038e34020c6ce191bc2356c7b081ab0445046e7bf807d012201ec08d8d011bc202bc01d8d5b035e07344b5411b9efe00ec03e809100f637840578d5b031a3fe4725803d0396081c7b987111b4a0abc08d9010831b3a4c6ad818d035237dc111ce4b039b081c1f78253201a1cea0c6cf7320de1c446d28e4b055e4214103803d0237088c053c7730e9901ee04880ad015e033403e803b00f6035c06780a71ba633a408d80bd1a81046e018820b0f0e363481287771fe6412438f828f00e20abc0e581fb014205b40278dfd085637ca053c09100f6033c06d80d7015602c405680af019a01f401d80a719e6347408d909d1a1e0bb4897810102ca057c0fd82030a2240943a985d70bda1dec3768d21023b1eac2da411b99a203f4018820b00ba44ec38b873b00e244bc08d81a9023a40943bb8705077e33f468a411b840244d469140a7812201ec06d80d7019a01f401d80a70096046c17680bd1c6e209471f81cd1c65046e053809100f6035c03e820b015e046c84b8e268237082c5b1883c814f024403d807d0076063417680db01ae082c05580af019a01740538d4d1c6e03f401888251c7e38cc3189047102e1ddc1578705074a38bc027910e814f0bb406d820b015a02bc066913b0e2e1cec3b6829101fa00c40388293104a029c08d81a90ea61d5c3aa835300c60e4481983430ded046e83781fb1cba39bc0b6841f1cc5029e057913b006203f439d8069014e06a408d40a785da02bc06681fb040217bc0bf8d55097e0f04053429381fa37fc1f7909f0352047c11382af078e02840278efe85230bb46bb872f104a35446b9803300e235f420a86311ade205c02782f8831b024403d80db01ae01f410580ab015e01740c68e271a9a38dc1aa80fd00620a543c2904d20a61c1c1d18071208e0fb431481c91c650636048807b01b602ac05780cd00fa00ec0c68291052600c484e84a9009e072c15c44a9815e03340e5906f01420f0472c42b99d9e07ec0b68ee50a1e19b4215916c8527082c84b8d668523448407e80311c26082c02e8355052a1e14826902720a61c1c0389085208e0e8c1f686291b6e072624d8406831b082c84b8ee280f7024405680af00fa00ec03d8c6f031a33a40688dd303923dfc6a0418d838e06346f680af1a820a446e980df1bf606346f68ff91bb2350401e82ed015e033484f82af0e2212a40d48d550e7a3632148cff91ac637620c6c291031a33a40688dd302e23e3c6ec82b716f90a4605680af1a82063467480d11ba6072675b90251bb21dec13d80471ef6417c6c680fb0295063606687830f1231ea03dc09100fa00ec0c6807b057207240668c5501a231cc176820b223e319c0b281fb204a1d4c82986ed0521072602280cd039242c414941c9819a05c40e444a789c2141a15cc07b038e012c17680cd223e319c41c8c7301be329c4128cad193a07363189141102d071e166907080f70bb410580ad015e071c03d8c5f221203f43ab8353072a1bb4410829080f702bc06681cd21fa1c8c149807b094e034415c8cf6894f33cc75b8e0c852744bc0689128839b)) (q (ReplayFast.packedGroup 6 0x6bc0c947598dbe1be22c3c587034d1ca67e7826c8323110c34c87fb0f8d023e1aa82b3011e0644001800f18fd023e3ac9013211e1ca41468005011d392e2bc81969c93078c17390a298ff0b5463f4e3f83b203fc0a64e3d89d638ee1dd86ca9c6f05940af4e338b123d6a717c05307c1389e086853902c5387e0ef814c9c33112c28a42fb8c62022c331820b20ee096c40b877f05f61e8c34c4e1397da1a145614e0d8ea611f26ffc065019537ee36d86f69bef1b443754df589c237ce37286ca9be305643728ded89d216341f3854c9bc31b3c3754ddd88a611fa42ec6230c42015442e4dd98c06374e14c866a9b831b942a14dbd80563cd42848127024a07ea6dbc59d0af536ce00c90dc9b5f15ac3c44dab809e02a26d2c0cf005e1dd20c6c18d00d936862b18fc89b3b1f8428e4d958db61be26c8c3a9200d36362b28362887f10fc2bd4d8b89b613ea6bec4e10ace14226b9c5970df512a624684a89a7718043654ced8ad234ea671cced19c5358e6b481af1a2133b66b18d47035e33b2671cce31b9935be6f78e29035a34426b3c71309f534ee2e085f299c734ec0d88ce29ac706ac0d68cca9ab706bc67a4d5185de08541374d4da002052a35dc2eb041a09d413746b78d6e1aec28d4d4182b2138428385470a92128c7a9421b843608743654d338fd620042f14d2981120b5439b40a5814a0ddc0514d25891a0ea41fe90bb088d348e2f585d29a4312441d4863107f9347631883fa9a33225c2304d1785c6078c8224d158bb216d2687c369033d340636a86f299fb03c40654cf785d20afc679c20f054933a60138c671e6a04fa5e9c6550ca62f4a656c64d0ca2192c5e7483b9076209a653c4eb0a760edc3654c9580c6325264ec46708ca3332383c70707e93256033854a992303cc0728cd29917121c20d870707f532166428d2909223472148c663052131fe1598c7e990b121468c4c7f811e41cc83f4c7d81b612140a94c7b85e2032a63cc66b1f1931ce07d80ff197d31be02a802a98cf182c62fc6e30d95315624a862b07ed2df606480c304de2d8e00d807e915f04240b148ad8a52128c20543e7893e0f9a455c36911530bc41c8431586d23e92187c31501820c3a453c4d90aa213ea44ec4d9113922962d090611143178c4028842913b154483084fb0fb2210244bc4e90b1d051e081819e8283051c00c8140912b0dec83048918eba2002447c6c50c412206271850687cf0ecc20343dd87ba00741f340a581d20292432c04f08ea21761d683de90af1afc31148538b3a178a3c4c4e30a1102ae05588a90d061e22423c4e30a1920e61c0835a902b180c3f9c4530cd11fbe27183d50a191e760ac879b8dca15323c3c31b02591dbe372834a8a171384285458b8d8a188c3108055075e0f7a1b1c4e10a1102ae055885d1102223c11d835d86360cda184c4530b250a8e2cb8fc4816b0f5431240ab822a021c04280ab0169070626285f8815702ac440412d8dca05641a540ab8eb61e5404380890156229404587e90b021af41ae836d112102ae08a8087010a02ac26b84e309d22274450855509f61f7c3b180b4815702ac4538115025a163c2c682a303760dbc0e042a38bea1e743c388ad10ca13143428896825b0c2445786cf0b2e04b441f86f505460e0444842a3854616241b1457f8c0619a21b1c78706c62194336867911550a8e2c98787038321943428679112e114c455412d810e02143ae80b5836e1fcc42b40ab822a021c0428089038222742af80ab10021d743cb87d709f61af40db835d0f3502ae08a80ab038222742af82a30ede22942f08597025a20a43ae87970fae13ec35e80b48597114c2c640b5810e021404481b706ba02d442b412d861222bc0e0889d0abe02ac2f08597022a0a8c3b788a50d9e1bac429812d09fa0ef4165858b115215fc332c0510c4d162e32a88948aff15fc081858e8aff211c01586070c410b2e2c68459089e22ac33b8896825b1f7c3b18115010e0214440812d0b150a8e3b788a5061222bc26b84e909f622843eb85a1038720042f041c190a604d444041398dca05642b38546815702ac2b18894815702ac44e8309115e1b3c0e086eb10521d74332813910ad0706055889d061222bc4238085011220e42bf88a50596165c2d085dd1142070c271858f0b1a014c28283ad020600ac0e08d030436087436586e5111d070608183ad00a6070423a80a3018603940cf845d0546386a0e1c4a5108e021c0458085038614042c7858d020622542568655112e22a4240844f0c42012c3e6c60700550b2e055889d0272215c332875b1e720b2a09cc1391101199608a8087010a06da2c5c1b710ad0b2e2528309115e1b3c165457f894a0c2445786cf010e022c2ce857f0fde210c165c6f10d461ab445641c39e02345c6fa85070382162c79b40ab894a045418488af011602242af876f114a02ac40087d7102a13ec27e86bb077a11b444b8f9f1156199433c86750d12219445488ad0c4e1ac41658480815704542af8309115e1b3c04380850156070c42b87cd09fa20e437588290eba06da41cc42511291f3604380850fbe1d8c0db476f810e022c3bc84db0c333ee43f641c3822a0dc444885dd0abe0c2445786cf038620fc1c086f48387021c04487970fae13ec35e835c8157157c08a8309115e021c04280890bc6) (q (ReplayFast.packedGroup 6 0x15d28e1c4990d654706278819d0b1d46fe24c845c9f7716847dd4bbb8aaa15845dd51bd8dc218fa8ddc32318cd46e61d9849f08b946de7768edd081e3b4a8dac4710932141c27284e308c146ce36e86caa36320a43f58f30a35f194451551ad83da252a8d5cde10b3a20ea8d4c6530caa2c0a8d3c46109321202891c02b027a448a8d2c12521b1468e0f688c089ab178c26a86eaa1b7141c28483ad21b546862d08c0c826f0f5c09b519f837617ca0e1c7eb038546761dd8460a3330e2c8cc519b871a1aca8ccc6df0dfd465e36d8648a32b1ae4375519387760eb431051918dc60d225e4c55f0ac22f225e3c55f0ac22f1a8c7c64d1bed0e0e1c18774a31b195c375518b877a18828c4c68b0c9a3f728c3c1090341461607984d2a30738f423051818daa1a2c378517f89622c028bec0f506251a26344868f16ad2eae2ac856317553ebe26d8db70abe3ebc6f0517b89f2146c20785e0a2f33dc4365432b80560cac761c4ed0d95150e2a6854302ae15d2409cec3102545de26d87791f6213e28bac05507c541c61e39070a153038485451738fd21ffa8b8c55f09f93afe75f8180a2df0b04359516d87e218ca8b5cde10dd61b4c59a5169878e3e628b3c7dd106237828b2c4050c91457e0a4851ca2af3f4458051518fba20c47e45147a0c22cc28a0c3d9227b09043124d018d16340289dc3d9090144de031806102f2212a89ac1ed036522460f685e7112206ca898c21505de0ab2897c0c1055a00940cf512d82060512895c82b1bc144a687e8b4f0ce62d4287ec67b0cea2d6a0c8c49103210bee16a82fa811f0b6404743c181a20f0268bc05d1a2d34562448d149917036c6454d418ace35023a0c1e10e810e1e16f838687df12541f750e585ae439283ac0ef20e9356e3698d5a9ff7129487e4f0180723fea75bc4211d6d3bfe77f8f009c9707747254d1d892a34725e9c64b17a5449e1768cfca24b077c0a5428d85be0a3281bc0df206d3fb62488fec9f0712347c145b783c616da41bc2e1106d20d602f8834a11309dc8444441890a1102858c1772161031e6c680c6814b03a4052482d80b620b240ec0cf1039423e178908ea22f010c88b4f3f85de3cfa22fc45f08ba138c891c3ad0a1907f60b681fca24318c43815119894645420cdc19b21c51cce19183488e0f1ccc000800d0e0d443e0808019004e0d8c1f1470d81ca449a12bc70d04ad4436371834d22171b1c3224fff84b23ffc03551098d920d32844c04721113f8e13a8fe29d7f058475f81828e071c3438151038b8e225a6b1c05102892fb66b18bed0cfa19ec5f34bed9ac631143408bec9ac719cc33b867517d1302e54c867f1815356e2aa84d90a3d22ee6b18dee917322ec2b088b898a331446ad8dd4a1fb106c81d50fb8dc643d6300863ea1e719344f94f898c9a249a761cec31f113bae076831290273b0c6598813196d3b0e7758ec2a1e31b9429e834c995b195c4f84bcb995a2f2a859c02f21653f5629a8fd48b0f04442c347058e960542071c0e30e0943b6022810102ce04fa875c20f0491438e271858ea1c303542458774a1bf1b2c87490dd8c1a00aa79dc6cf1e761bc2868c3ab1e8511061d3846508813e8e10a8fa2a1770b8c81150b3819e43c2858c0eb010542be06b806a8237046c1ca50ad894216242e850a38c1e11443344e6d81e239b40fd40318062036403550a1841a09ca7aec2d901c21aac7ae489f840e094c113870b0eed226e02780a09133227c44d85591131227e2af8555113d39763188e5c844b1c9c3b88224a13f136c27c509d9052136c8385099840e39ba84bc5e90aee173284ac589034142462498152a11f0d7c7c9508583a603740a95073a0fe423c69450718fae13e282fc87507e221fa828c4f30d9531460d881ab19d5031e03180670a96031c3c48c510ba1412e2b581faa08f07848a3503ba076109c2168f0ea0773be42198efca0731b941a8501d8c42405e362850ca01715d42b98ffd89c2143275bc4191d6d3fee15e80929ff316c43fe874e8e1f1c3c25d4feb80ce018c3628fb98d7e15327c2c7130dd53db606c82d7100e054c38b800300d53cde20e842919253c067808efb086a3bf2780c42b085a3c4a77fc4150842107c7844eeb883e106c2108f209dd3007c00b837306ee04f2773c20b20ed3b8e16e90469db30b940ca4d418dca3502767cca50822326a740c6df1d013b0e761843108663c4a761cf0b086a3c3a760c8290fae13f275bc413192d3ad637685110ba53a9e30086229d4b1254172808700724072751c6c50d7e152274fc6010c4937463e087768c8f0b8c80146438c8e1afc3214cf19982074c65e4ce799ce37440d78cf099cf06c40d58ce69d331b3c3784e838db63a0a62dc3811f8931660ec90b298a31b747494c4f989e316c62681ad18b1313e6278c51035e31aa627c1b10356313a386c013000a1c3274bc4d91f8132ee20d841919751c8e1d287229d17031c03380630ba63a2c2e84e9380ce018c27085489d1713a42a44e8584b61d2c0a6477d8dea1df44214e8380ce01943234e8180ca018c1c5832306a139f630086449cf3092c739c373049139be16b90768e071c0c12d4e678d8a1b2410f4e65855a0dbc1534e61840e3976172825a9cb7440c3e74e59809202023d6c7ad0f853946304863e98ff0eb422d47c781fa) (ReplayFast.packedGroup 6 0x1b2a0f9c1f301954a361c08d00a517018c944c395068d4a1e278858e98431b44610493d89de1172499c9330aaa24f2224c47d0ea611247ba4bf591d21584472492d8ac224b2475c8e90aaa23aa5ddcbbb1762156c5fa52858dc21902941c15d0a914a0636786d318452e3e3678b8ea4ff0eac204527d850a1e0413f527b8caa194c4fb52798b8237ea378c6d720d21bc293bc0c30ba92a4626d8a90a4eb131c25f80caa3b347642ac8bf2a2af455c5ad52738dc21b2c86ec60b21b949c6906802aa4df2cac2ad8afaa4db0f3c286526b89c21434934c05507c200a41245069a0d21472933c6e121bd499635e857ca4c73edc591526182920d1a6cecd9d104d497e1168239005549763728fcca4b713ac63348a7822a229a92ccdfb0d5e40cc35652578b961bda839c2d520e5495607086a705b63fa254cc6830cea2a62929c7e1104d49461f4863ea49f1cd43d585b09143228437a40d581aa19cc33c86751571303e2ce85a1181d24de2ce85a1126d49362e4844b0b21492e25085cca49300a42795239a47240e2923c07b081949162a3854909461742921c0c30ba549061f88f12a47f13ac7a0523d89d646ca7ebc43d1fad48ee27586caa4731fb491bc7d9213d48d6250845c9f0b1b4c7c28f98a4670f147cc51dd8b2e37ea5eccbd90d0a19dc54c4bd997b219e454251d3a3a6477281cc4db0af9317e0ac903897c7006c01483de9563180462f4a89956219dc33c8a8895632f8c3428ab0a46308f4313513b8abe15844914c0b981619cc33c8a9a9803181c1178624813b027489d4bb59802158c5da522fa00a3d5a8efd22f0abe477a917cafb0ac22c725bacb750ac22db2916c81311f148ae24e844b08f148a625085d2975b0184031818097572eb42af8baaa44f195c46e4bf19e4239142ee8f26976f486c5d6cbb717e2156c5d64bb78aaa15845db5225880a190a5c6c6cf0da22e32907c55915ed2d06283920f0a192cd69128b410b322cd2912c5a10b3a2ca27f5c5d11fd523fe481855911fd488e4e786571379488632b8afea43f2d6c90ec6571601486e2ac85631241486627091b2a3ef248c2ad8938a3d3030c2e64c7d811631f28ebc607043d469e8d3847ea3ab0eb422e41c38b32070c7984a8d951a19dc33c8673151d4706371906584ca3eee30086409c271b8c8324d3b84d21902622c5a10ab23cea561c5511f752ade1dd8620951b384c33e867f1519035606a867f0cf62ada06acc450d062b0a011c0d5004647a25f3c36f149d22560f685e283373ce444a4023a3aa34ec5f384e30b1e47040cd8023098a17d42f8856b23ee07ea8dac56316012f9e1b780d5236a475c5f351b5a36a035469d819b23d2138c1ea836f0a1a120402580a101ce1ac28dacd3b09c6163c06a819b08e2143408a91b50a9e12940c28b471122261a90bc30304f948561338389068d46862ce91a0a427168460b521185d61aba907c12f0ae54836371920b8c1a1b2a901c04b01ce02828fdc6e10ae5406636286c1203103561b780d5240547b625685e0a3c704bc80e51db864637d280cc2690c913a662178429083a3be2609c5a9182538be2718e2e90c3181c117862281ab476c8f186791a760f540db84e30a1a0454283854f0336163c0c2836f12da28fc8fd80d4836f180431040d58cf2294c4308463149a40647e4882901aa1d7452481b7098a47b206ac6cf03da20a441388310eba3ce44028785226a3a6437985e7006e03521c1c6e10d95035624485a501aa0e0a717c5070f120eb47174023a41611740148023003a448c2b590daa417030c24c85f5209617c2904c4e300aa01442864a9189ba2a427cdcf9b1bc1481e191836aa36346c4375455d8aba0f1c27c52058d1e1b5437851cf84ca473a8f1c36f23c534ee69d91d5240a47a61b791e8a40b34ec1b79203a3c647568c991d508c148063fc87b6a3ff168437851fd8d821bea69dcd3b06de47f48cc8ad8a3fb19e48cc8a3a8c6720bc4058632a3f71bf437b86c106c2163a8fcc30b0d6945b62ff868f22d91f36313862307b21f3269dcd3b06de290c33c8b22a3bf158c57a517b900a1f9c3ee86d709b216848bd4d3b9a760dbc1b8896d0cf2261a69dd1df0b0634ea8fbc0f10d6947ce191912b8dc60d326e0d0b70d6534ee1b791df23e647ec8958d3b0cf22d1a69dc36f23be44ac0f6867916022b6419191f71b8234ec3008ea71eee188423886b51ec2204a895ca49147e157c0f68a3b064647dc69d8f77148a47e42d084710bc63c447838803082644aa8fdca530cf22d726e0cb4723ee2c042af8b5507ce3f2441888050bc6168459884e91b8134ee2748dc10dca34ec1f351f9947e3ddc52285a10bc63c4478f8803083244aa8fbc5750ada13a46f886e51a7547d607d9084a3e70dbc8f551f18dca05642a351ef898a17d28f6c08d090147ae8f191e9949e1a0c5a751e7898a17c28f2c30b0606032a8f1c67523c5406680c8a52a3c719e452551cda39a2f9a8f0c04d0151477e8eb836f23b62f9a71dc3b91c7547765898685149d476e8eb836f239947662aa855f1825473633a91cca3af464c22e91d589321ab28e9c6790cee29028e8c0f50619473e371873297cf2f9c341868115192f9e55b868517cd473633c86771515472e1b88986a3930f7c31251c78c9637da6d0c82b1b4147163cd8dc102b2))))) (q (q (q (ReplayFast.packedGroup 6 0x112c47a92f10ba5023e7d788611d1a4a5c0de83d1005623d4951932325562eac04741f382b60d32047c3711f5e218474681bd0aea188c0f988f91c9a0aac94b83d1005623d4951890d08c61a840d492ab0b9e102404793250ba24abc1a189372565023e1e8857511ea4a5c95192ab0812173c43082ab121a23e4311808f1e4a1e0449b90899e4e3c442108cb4811f173c47a890d068e4c443a89089102611dc49b808e9c9b39342bf847107ce4cac4094f07a5464aaa0f9c3711f5e21847469297037a0f4401581090c4615d40f988f911ea4c8c20485d1068e3c941ca830324f917468448261214e204a0f9c111021215d492281c58dca23d20dece8d037a0f548f141bd86e24c7c7d78e8d252e21840e286210d8a1b1c302932d1f5e071431086050d8e1b140db837110c207cc74692970056048499881bd022605540ab840915ba173c2b6839315a62cd47838ef31e4e3c442099314837b04847d786210c0a469c94b8109037a17442b6817c8ba3181435f86c5036e4ccc23c84c1039217442a141c59f5e3a3494b886107a2071436286c725264cb60158121250e0664089859302ae112c2e95293838a187c36386c51d1a0f441de83711f5e07cc3e6812126624a4c089815526594a4e35f86c702124ca40c28add159a2b4c9498ad0a6673e347ba854ca6631afc362854f1756055c922532f82aa0d32994c34d26120d2a959d2b31d520b7c779531b82b247c4364876e838b3ebc3118e8d07a20dc443081f305564a5c0158121264a0714994856d26354cae13d86b4a65304840ab932908ee1cbc35a827b02f1071609081c50212043c08881bf265611f436581790ada130426486e504ee09ec065839305e94c6e99692a302aa4c6c0bf827706994cb651d867915b14ace7548f111e523c9c7438f190c5e0ea4959532b824204240df817ca65311f426084c901964c9e18186aea64b11c4356531b8d821b0c08941f39d1a180c0f9930587aa188294bc3d9246107ce7d78e8d06e2180c310857f10ca11c42269297263e032c0f9830b26094a5e18186b09d1b0ddc7d7886126324c4c98e931b06e24c7c746802b252e4a1c2f486ac9d1b0dc48e986031d1a188a991c6e326430994320531fa22221a298ec60507a6188298dd1d31f5e4c6498988610c0618841e9931b263a0dc42bf911125aa115c97885d3250d4c7698c8faf2636180c31083d32626218443488f500563edc2bf928708ae174a98dc6030c460dc4746493992723abc1cf8e28811f34ac7548ec71c0a3bcc069808ea6334b648e953178c4e188c30283dea62b0e0456f531387b648c2988c34704ea188c987c6c70d7e0d2a986c25d043d4c2e8078282a61309841ca490f8702243a8a7cea70c020994983823d229d4c1e3718644a60b01e407b4faf86ee3eba981c6070462188a853c4c1214d472630391c8a6030c8c92e523b8dca48ea610c6d318413ebe1ba8faf25f20f54447850d025e2322447c3d5111d4bfe09781f50ad617cc0e785870a113ebe7d783751d4e06dc02a8601137247d612286e31a753ebe1ba8faf138215844de4faf9f5e160c97c4fdf894a3f7a7d7c9d125f20dc48fa89c1138e2744845843d08a62f247d789c4a5fb091497dc20d24b94be64ce8685137d4bde18d8c66a5eb4b9c35952d18b72225a933c4e124cd470e96f91c29d870f4c272850c97271a1433c8b9299031ab464086ae9d1b4b2467b92d09ca71b847614e4d8c0615fc3358d039e7e4baa2a1c6070a8533e667c8e8d1a120adc7294cf999f20ac415e8d0299f333e41598e4c94ab0e0452a52f387020d62978d2a31be54bbe24e85d2a5db1b0432052eb8c864a147bb528783324a1a6f9c4e91be548969429224a5d3464c23052df81924b7a973c2e90cd54b9617482a4a117180c311908b00aa1882971cf2525c30bb41864c8181ea320296fc0c306194b7610782aaa5a315fc96891c30afd4b6e084815ca5b3180c96bc85d0afd1d5e0128756a5ab0eb401551c9803600a48e452d3829a002440352d1a326116a967c2f105594b361dc845aa597057c1a652c98c0619aa5bac1790ae52dae5ba856316d54b1e95f923fa55648fa962c15924ba1dbc961c2f304dd48a62c792290b254b063f08e969fd7128c20345438d7e1b142a18feaa57f0c6c6f94ead9d5a0d1a95ec679146d4106064840720814aee2098ca09fd73de47f5802aa56b13c40cc92b5257348d42c952b58b1a163c22e81991ef147d695a89cd0d1e272a5b6c08b092247d25b5cb6b0abe2db2503c685140d4ade37192a30d954ad65e489bb07023f72959c66303214ac615c8178a43715fc15551f7a43647da957c34d255b04343654f2581820e5278acf1519763c92955c6e51d854aa653d855f14e9422e301866f2116188a953c31f064200aa951c3252545444603280c5251514ce02791108a4f14cc29386caa54b055c0bc52a3864e00aa950c49d099d248e48f855f12453db602e8f6ca53f1aa41a4529d895a179a94dc6e509da0c9c365529989ba16a47e052979e6a00ac09385089793272c32889bc976b2f245da529582b247c42a584eb080d4a4e2ce9238a52305641a34e218d920d225c6cb8d0dd5250e807827c92730e641cd8e20926f24dc4a185a9127125064a4859912811c1e02f87068287014c1ef8143063643a2947c105020e) (ReplayFast.packedGroup 6 0x1b6c90553bd804e13bc9ddc19f0b254ee61e7844f08fd44f61ed913ca76f181c11880b4a76b171c39553b38c923ddc3345087a10e20729d8cb2d0caa2bda9d7c5890b994eb607d814e8eab11dc3aa53ab804616324a0c4cb12812fe62b08bf8a7532f142af8bae97f3158c5fc49ef8606098414249518ac227ba4a0c1f90bf124de49b894112a14e9e2948f76a74b0ee42c28460a6cf0d349578df502bd453627185091e0f051c2c9494f84360a9a495c01b229923b6783894b10f61a0c34086750cf623b4495894d129e182439e866b1b2a113463d838d1f653c1e36d887b0c023ebc4a793a50c420f441ec867f0ce623b44a6930327464e6c964873d005618fc9b3844d1e0e101211fc23f1d4d4e9643d8faf129e19f449553a3846e188a9d0c3d50a0d4e7e783802aa73b128439e539b8db619026ccc1d903a207746cc4c6580b23192145ca4d15d60a2c5aa4c6580b6017c632539980b2036416a8734a34b138c191819d23494e5e27086e502b215227cec6d30b323e72834c6d720d21bd29cac4d90dae41842d0855120d11eb62b5850e879b0e9c22187ad0799246e1aa8663123504e62708138a72736342b2939180a6141a7d5cf9709b23eaa21fc4dd087d4e3e0ac817ea71b1824335538b8206041c2c75389898a11e2171c2e304b138863608e20a24312548904cef8936102a672c5f101e617ca0d8c1b1035e06ac67741b199ca06c46e74d3f9a7e333a9c3ccd51a8606b46a74d3f9a9606b469f4f019e0228bc3268a2a9e03192c3298a32844b00e415e82251e014e16019806ca6ff180c9bf5383a51e04f29c0c2a10cd54dfe97390caa6fb086c152537b86d20a4a9bcc3b107c14dde10d8fa4a6eb19fc33d8a7ca6e704340b151d5893247529b6c01926d94dc602a802b07a64d2a9b7c61f26954db601383e0a6d700a4013832d21d14da60778082a6cf0854177826c862703b41758312a6cb04240af4f8b808a3e2a9b1cc330abe300a9b0c49f07661032408c62d1cc21dfc4088658a6bf1dac1fb935d801a004c83b535b8b4222f60f688bc918b25440f688c4a6b319fc33c8698a6af125c34f53558b7a163a9a9c15903014d462cc85e2a69f1914951925ca69b121425c534b80aa09329a4c26301954d1e11d8ea68c8b182c2008644a5f70c6c97d92c4a68708ec4308f590c460cdc1d88053024600aa1ddc6c50b1e164c1dd9234a683128422d533d8d921b0c2a3533b8c121902945c48109a6113423f510d80aa4b52864c0f32051431e07090c6a14b01648524d73848a0db47d24bad81de018486448a785de032a1fac48d07520fd210ec2a9054a0874334489982124252444c0ef0bd24a82426c0e9093211cc051801d08b5179643485e510b11eee3eb87ba8bcb21d443d884d10961564740886d018e0194031834d062e1b241a3837b10de229c414883110661e5c3eb88050f4e0d640c2888910de21ec0328061002e00842f284ad10e2226444a8855025e0ddc286913707aa079412693410741179644c85e4914f3f24886887e8bcb018c03088950bca21540f293429133165c2cc933c911321d4425887b00c601842b68873114e05fa428c37b1ae5213e06c806c909b031c0328063109a0d34434484d818a019443483232515031e43d933b0ab221d44268f6510f64cec2af854f003e005c5d6813d018e213a426d33b0d82213443d85590a9e22647da8850909b21ec99d855f0dca22247db884ca6774d1c43d88690dca1b7c99d8874a68f019403188690dc61b7c1a3887f110a0dec0de865110dd137e07d84df0a394d1621e8668a68704bc0bc534185ee09f299fc4d90a354cf62c78876a67716844425339882a3c1299bc79706b14cd62b1906b1f914cce0a2817ea6631b74033806309d2171c2a6488b80ca018c36386bf069921ee43d888b265b0314032806306360db41a3834d0dbe0e52886c06700ca018c886532b826a15b26b3cd670dd54c7e3eb8f96a62b405c312438783b60e1a780c0d31e0138de0808e3699d300a4674502180b6408296ec2c325ba15fc126501f8c62407c72e5311884e00d4036530b8ef61c7403592bb800a096a62cc08718b14ace0238fbca5270264224528780a63e5409f52418c8619043058404a45708dc753504186e623d27d7d2591b293a36328924097fb014c1ef4bc780f2032a5d8c56b0a1120ee17b86ae8ba3112c2c64543977616e45e38bb10ac62ff20dec83b1bc1049e3358f3f0c91023e1ba83771d1a160c7d78e8d252e21841b8808f07aa4c7431086c50a1a049c98f802a811f0dc498f81bd1f5e3a3494b8861011e06dc31086050ba2150c820802b250e48ac2e950418aea3a8c015815b11e9150e746808f036e3ebc31086050ba2180c0de8575252e469c04c87490a862eac47c8f1f9dfe326495d8cb68a87218431086050c0600ac2e886bf0d8a189c2ba90410a86429c7ba90a124fa432c23c45d187ce072423c408f837a15d47d78e8d252e21841e8802b011e1b14300861f0ba23c7c94381991fd6164c22585d3214f056c7514f1f8d7e1b140158575214e2eac2e7840911f2243449b8f271e22422420c90d51e3d49161ca834a8ba31744060830323c7403c14350a7a0821744726c15b0a923fac2a345d184e64c2c185827e811f3ebc4308e8d252e06f41e8802b011e13c494381990b26)) (q (ReplayFast.packedGroup 6 0x2ac0418413083a403c6668cd51ed205bc6608cbd01ba074c811408399b2011c04180dd19821e3e7b382f58dd23352041ccd90d4a0b9424a86311e96206434c865b0d3a03bc03082f726be0e1466580830f1e335c80f849d075231ec17a8cd09e9718c424a904320a60fdc68ec0131cb92ffe07082e50836448217accc9198e0b7417a8c4d01b2448420a8ccd0f2711c48ea42f58932332466382dd041618c412d877f04a20184077804719b21e4c17a80ca8f271ee431884950f26335c4078cc11ece3354289841d07f5203e06e81d70fa11e4e352849905ba2ffc3c9880f19811e4e3d187b9092a17b47b38793083a33525ffc2d5041618bc12d877f0f461ee404486a507de125417d873f19a6334406e849d198217b43c98413207e2eb62388ccc915f0bdc45787d101ba33043578d1c915f128c352862d05ae22bc65f81d103b2330465e853d02d64412457c8af198e3b8c3bf87a30d32196c3318cd10b123e32457c4a300c20bc463d836901d6161c66081d3197a14f427b88af06860ddc9be43bb815a18b4771877f0f462ffc32d866319a20eec7c6408385ae18b45ff865b0f1e096c3bf87d30f721a9412884970fa21a740ee81e103ae16942d78cbf197a330425e83fb02d6334c667936521aa020a3c7c6a50c5a0b5c02e82050016004c002820b198e0bc415382ad055e0da417e8cbf0f1e410c8268c5500da333c6268bad19ae125c0ee873e975b019c17884a3175a31ec66980eb091649540e88cc097ff446c24184950916125c2488ccf19a6335c668806717fe082c66382f10e862e925ffc3b319ae18b416b825104b62ffc6268f431e964e9c29a928519aa1424304854323392ffe806871700e51f46352862d05ae1cfc04480870016331c65f8f8704b60da417882af0efe0aa43d1865b0d311cfe16b90772132082c661908f198d0636316818d27a50eee05c83bb094a142c6488cc103a2075c5ff450b8766127c03386a50c5a0b5c63d8cc704163b8c7c3877b0efe40341588f7b0f461c5c66186990cb646e42388ccd0e7e31347a1850b1f0214442748cbd256603e40a743bb8d4a18b405c82d719a60fbc6678067093e0ecc3e8934b19960eec63d8cc71dc61dfc3e987a3218e1a64231865b08b94d2e0f181db17ff335c2c48cbe8fa30ecc24f86a51eb61184231865b0972446c3fd87d08777334c1f78ccf0766019c17b86b10d4a18b405c82d7269632fc0e881d903ba330465e8cd70a7a16149b08bff02be058400c92b704b218243bf83bb0fa6118c8634bff82da07e466a878917fd4d2e31680b90b12335c0f081d7197a330408481bf1a1e331c771877f0fa61e8c25e85a50d390636000800b03194396045848500dd3d8e8728cbc9d6b0e646654d1d81c23d8c6694899a00632f2407c1d303a232fc65e8589113204241b881a68f2718c468e8eb50d391e2e66c83ef8d4e0b6c07083ef05fa18ac243878b10324d623c5c6a705b603841f782fd0c56106440786830cb10fbe315841905b61a9c07084870f1e1e2c3c990430f7e1f4c62a83fb07de1a7486384bd07460ea42d0865b08c6334491a8cd68e47332416d86a7090e038420d8cd927d64d2c3c882fd055e0e643918ccaa6971edc38f8c55000e01b2391d121198a0bcc106862b0ff21fec32c869d0c2a1bb43918395199a0db49a553eb80d20a1a7a4d3eb02c20574296801919aa105c20f8cd31e9231329f5cd19189a4fa60b78cd5083a336287fc39f199134662108cd8974b0e7c66045db85ce122c20284070a2214f4298862919ae335437781e30d3a34543d5881a8a17336c7a18f4b0a2214f4298862919ae335424b850b19960b9c37781e30d3a206c3d585b50bae176c660836302d6248a285ccdb01de126c0318c7b198e0b847a1853d19ae125c2988cd51e9618a429c8f8119b2032c1798cc5244a082c304825b0efe1e8c34c866319a234648dc810908e24acc6668cc30c3610a4408408381d605ac3c08083201e006487f853119aa142c29e8cd706ba4fac5d28923216a243437793e919952e966668403093611ec2328cd308462e929f4c06727d14fae2988cd50a7a335c033849f124642d448686ef19964fa6893927ca7cf18c41d2849507f94f961af83771f494f8e24580db0d4e32ac039534d81961bdc24e86b2a2770c2c35a80ef050d24be4978c9908363c0a497c40f082a32ba491c9232276158c4974b9587022e525b3c38116cd299e29785250d95295652a8a66923314d429d8fce84e34d34138490f921e24629a6d0a1050d35de951876e88d31b942a3446588ca35dc2348cd288cb11bc2328cd09cb7036c72d934ca7c30e9462a53df890e177c20b84bca7bb007420353db8b861bda9ecc74720920a329ebc04b02894f560298144a69b11949a653d385ca01ba9e8c04900fd4f3e1d683e28c33136c30c857a96cb0e045b248b191aa07b445853cd821e067a9e5d2e70d5d4f263408a72a78f106c2078c9aa78b10947854f0d90ba0f72658ccb108423c321c1c4e107054e1e36286c10c7d13ee26c855509f531466289386a077057c1a550078d861b1c31f4d9184ca0a1269fc421207506262468d90830f061c0c4900699cf339c69f510b8d86442a30dccc30c3633329e1c4e10aca15220f8c1ad03e14f0636d8e50a77f0994183827ea02f0f5480b80b4a417) (q (ReplayFast.packedGroup 6 0x1e3c6608061076a334c23d846501b6121421285df115a4fbc3148ba101da42dca0390b9198a0b4c40c8cc69743334c66486ab0d622ea22efccd3084a1e3c6608cd50bbe17e45d043b5a5a60ed4013878f19824d2465e90d30a7a058c633839b0676332a9a4d2d307560ecc9a480ef003a403c3c7814902f94d2623f8888a5a7128c3c78cc100c23fac20285110a5214f466a8cbd281a331466d8cd9286a4b4c66980ef26924d62969c48b25a550d616982db28694d6666c806101de3f645bf88a7216e3a7c30d9358a5a7074c02d80db0bbe1a8c21792d3097950d6a038cc88e0b1c14171540d8946101429e940d19b550be7f98ee2a81b1e3c6608cbd03a6503206dc0db01be50baa19cf69189950c606e80d9285f33043c78c4ca85b102c667542b8066330aa14c7ab0f69509e24a84970922333c66b93a719a14aae28c83faa2371c5c3a291249cdf4aac202439d873a3322285d16319990eee03380cb18f60b4c17982ed198e33146648089041631cc12d80d91cde1dfc1dd87a3085a10cc88d8ccd19a6198c668850b1e8d509617284830946126c24f869d19ae334c668843301b643942d284bca8470b9c66d4b6399b210642438cbd16c6313406d817901e201cc38b87af2846330c85b86bb0c5242ac1fd8cd10a32128466b5423a7e231325b1c27901da2d8ca10c0ed04f20bac137807f19b2011c0248e9f00923334023861b04f20bac4f884250826507e6698825199d5076660941b867e5012a0cc0f11aa94fc624380330866475439087d30e3e1fe406d8cdb0d4618ac25c86810cb143de19f8eb4a163019419e86cb21d2043479a84f29f0f1a8c66c43a5999a0e947c3500b84f23e3e3c58cc89ed31e3c5d24f518012052a408c62b19b51e3e4088cd90f1e332413c8f8e8f1f20443c78eb4902333644088f6905e9204666c82f519b63d446668cd9198a05dc8588811084a334c2f7900aa16305dc87b4f51999a3364662862d21621a8435186a519a6332413d8cc31cc21dfc3dc86e919aa17bc7a88ccf08260e949f850b199b23e3e85882f49023330c30d88108f1f506c66c9419199e3e3c3c78cd2a837011c0248ccd283609e46648cd92832333c1d28cdb0d4a3e1aa0dccd905e6006c1378049199a011ca0c861b1d3e333c20989f0a833018407582f30196126c6698cdb0d46127c66894190d621ba466a8f69199a11ec64e84251751506603080eb05e6032c24d82790d5a0c4a867d0cf02a1505e1f38cd0a81310b4694c40707563332639c62d19b5176e1ce8cc081c3336c353848b01c218a416980c90a22176c65e805b03be4fec66282ef0c76331c69487fb0d321a7433186ef19a2335c6398c78a7f7077c02d8e85208a054c82994089d0b00240058e848bb710042ed50858112082c7374c738512150c288853d197a18a42c48cbf282a33240ec8c730aee022416993fb19a642140a68cc10e8e40240c981a90785505616982eb198a082c85453fb81c23162854c25b0e9638fa5dac6a72151150e66d8495092e12446678cd719a214a466a938d0a523e341b185b90b8e2ed43498542915f32f40f08cd7017218a4288820b19aa4fec66582ed1992336c370854919b222bc1dd843518994fee16981df0e0a096a9c2ccbd067e332a956c33f02c6445608592aca00303d49fd42dd81da313401980f1198203d466980cd03a60b74242848719a2333c9b0851100d640040a842dd819a03b462680f119820b7466281d30066022406180c1270a333c88a827300d6405438b82df0e8a332c0a8833906821444923538581e233040768c4d03a6022402c80f519a6033420d93850e2e201ca09c2e119b5445601480c3080d0b760e982dd200541fe16a82b1222a41faa08c53d19ad503e32d82aca81b1444382940d0c5a3362a06c2e504b1502e00880131d091ede3da87b71ef63fcc0a69409801e096a969c7cf0f96409c9694257a74a095aa03c06101da032aa02c39b1995500e20d841f19a617a466a444181ea334c0788cc1019a030c6668c9d2622109c38b87210f521f4c22084b70aee175c2ee85cd19ad500621083f72187430c03953fd81120b7c82253f5a7ea4fee9fb8cd2a7eb4fd462680b10176120c0ac93ff1fff458c6778405199a18a4371807b006a0cf47ff8cc4985f0b5c16e8cc9185e331a9fac15902d64fec66993f519960cec1a193fd27ff480466753fd80f63d0a9fdc159090e121466793f99eee33429fbc48b19b54fd61cd8cc0a7e70ecc7a14c6fa1d231ba9f8cc5519b54fbe0e981d1197a32fc0b7852d26c94fb637685b4a7d732f49e9c16f19a94e963178cd8a6bf00cc2545359998e330c66482d1056226ba48cc01b0052086410b9359042a088406180eb01de03b466482d1042a331c1588cd519a633042ef8029080a24642fb89aca6b3299c20280c300fd43fe87f8cc0a697083413b826ea5670b6c66d5201892a336a8eac0db00d93e3e3748cd51ed233341d2817719b60fbc3518cc91f1e3e1a8cec20d1cf1431e07086ab097941de1f78cdaa03f106c20b840f189a33547b48ccc9f0f18ac666861b0826315490086589ecf18ac1d486631f0634943e185190a26410c65e8cd518aa104c2108ccd189a05bc86a4ee788323b9a7a5c4a127493b9e7bb8cce90330224773408385ca18c424a825107d2011c0778cd90c86) (ReplayFast.packedGroup 6 0x118c1f08ccc8327163c230410b821232fc0ed8345198a02dc07c801f004a336c08580cd01b6032c669849b093a12646678cd719a218c4377857906d6144c66a819310361f149ab8f830cb63994663419381b6334c24e8cd7093233442bc80b120261eac0c985b30352175c0f581fd19810dae69094290b6d042e66d8109197e076c1a28cc500ba021c05b836b02161cdc39a90451fe61eac821840d0a221974667863107fa004c12d465d8a22042465f81db004e14f42988cd719aa1bbc68a81c919a510360848cbf010e02dc0ed8345198a017408587370ff63fcc013840d19ae19743188409199d19763778345198a02dc01293570cb639947718cc6881b0d146628109197e021c0ed810b004e38041cbcccf0c6242ea085c10b0212125c24a849119ae333c6688f9126c10dae66d8345198a017408480270c520e5c37086db0dc60dac206848b092a334c7a18cce881b196c3148cdb197e076c04380b70e6e1cd43fd90130d3e1bbc66b939d03b603e42ea85770702065a1b5c109197e0d14662810b016e0094732836b198d0e5e3148cdb021232fc0ed8345198a043408580b7004a1b2c3048e65198e20641c3c10b0212009c24b848b092a335c6698ccf1f223d0a1b5c1db06f60174043828906aa3b8c1b58b690ef6414c3d090450d260e1a1a2c39702aa0cfc665834504ca0e641cd8cc91cda33021a2c40d199e0e5c19f8ccb02b60d140848cbf021a007c32e80cd01b6032c6698499093a33442ca8cdb19ae1bfc2bc86ef1786304232ec109197e0e5c19f8ccb081a333c012826f19b6017c0ed8087016e007c24a87390f921c24669865d019620ee64880f521fd19766698495093212746688cd7075215e432e84468e1312548058c4d08361c243d8c62b19b110360848cbf072e0cfc665810b021a0d14365815502b6009c31d9361081a336c66884a319ae165437f85790dde25221cbc10d021600941398397199e18f631d863d0d950e5e012827319b618a41368109197e02dc1f48ee7107631343d8909b03ba335c250849d19a2334c1cb87228f63125407c802501b6334c24c849d19a2335c66c83a90af210841fb8f670f62331c80487c11c96111c1a9940ea13720ec6268cdb092a18a4043909a90770fa43c7883b21fd3b9e0128cdb04da007c0658ee7189a402c0778cd29dcf007c06580cd004a09cc66d849504da18a40848cbf010e02dc773909b9a321c22773c01f019607446608c9119fa1c8a05bc0b719b539be66980ef189a1084039429f9a3201ca05bc0b7199e3b9c84d80bb015e0b4c01282db19920a7c66883a90e7a09bc13c8c4d19b218aca004397999e09cc1368fe30c5220ec6618c4d26be336214fc2e7199602dc773909b05a6009414f827327820e5a14fcee705c2331c33382db19920b9c66580b7213602bc1698025064e0cfc1a086cb197a044465f863f04de1aec13c8cc3189a00cc87340b799b60b9c66582d3003e02dc668849f01963b9c84d80270032009417082db286a331c6648667224e0a7c139826d0c7a0c14152832b06da4ab40bc88f4853f02dc668849f1dce0b846638667004e0c9c73740b7a13602dc05780f9004a5034a118ccb067e0a7c65e8cdb05c20b6c6638cc919ee330ca108c4d21df00cc877814a853f0d4ca06909b016e03e419f8cbd053e31340a587472012507c2518cdb19ae0b847258cc7284b0da465f541fa86a336a9acc01f01de433214fd40d21360cfc1938027053e334ca09849b198e0da408984ed08090a7e05b940d21360cfc65e80f902963dec38e836d087a336c7738019004a0b842bf8cc7053e4d64126942aa81b10f4773909b05a6009439e82729dcf426c66d82e1198e44c41738ee6a7d70c9c084833f1f4548963a08cbc9f470dbc7d1836aa137389c6624ee786be332a713c2e519b531e637b87cb8d7e19a2394c62d05ca096c3bf87d30f46509212ac60d0052009412a8cbd02c6389c20186e11f9e489212ac48b01b61834314802900b64fac12a8cc505d6085412f863d0e52331c66c808905c21a8c39b88070ff61f2c34c865b0cc6334424f8c7908ba13a42318ee7097109569f580db040a0b9412a80890116331c66882e9041e127c6619407189a096c806871721350956172805b0916036c1028254a7d700840f081d303be335c6608ccb0946449a854c2e50a3218c485453e989161254a0f53df873603c4660535981b64d26036843319b13d4624582e7208900466628207199e39743bd877f1fe63dec3dc80111ea2335c289851927d53d466628ccf040e39743bd8f7b20a61254172805d0f1e330420e8cd301b64b4c66a816f27de32f47a89044a5a7036c6628ccf040e39743bf87d30f1e33047c393de80231254172863100ba1e3c66083fd07f6003400892d319ae107466980db082e1cdc9f78cd4a5a7411c9f48cbca09f0fa432140078efe40343dc871707ee001c0384ba182da413a41dc2790c85177e66c93f1198510763c78cc100c210742ef8cc8883b1274077841d19aa17a441d84d2883b12741da8ccf19b210745d08cc919b203bc6678cdb0d4a4b4c7ec8b7f07494b4e66c8ccf19b618ac664806101de032c96988a704ee098c66382d119860ac453f52d3999e336c6648cc5010609fa5d0c0610f1e33042efd03328090ed666c92d3076633441d58ccd0946)))) (q (q (ReplayFast.packedGroup 6 0x144428b8cd50bd217342c48cd10116201c38b8e6f19b116561a28cd706aa32fc0858ccf00de32f405b80f902a61c1c045841519a233342c48f46881b007c06680db019612746694345868a331420682f300de32f40f0810b199e14641aa8cbf0222043c05b80f9004a411c3a787b90b2a054c044808b001a331c66883fd06d218a489882730cce0d04365459582161654667440d868a33140858ccf081a50c466482eb0b2b336c3d88594881b332c0858ccf01f201bc65e90470e9e1ee48138345198a078428c8355197e043c02d80b7004a054c9fe800d198e0ff4177862904e6336c1a5876f0dbe1bbc4514345881a33240858ccf19b618c41a2806f197a078428c80b701f216547428152868b042c667806f197a03e41748cc7068a411a206ccdb286201bc65e81e10216333c28c80b70c620eee3b5935d07f90d5666d8355199250c41dd43558b6603240858ccf081a3314318806f197a076407c82e905da331c665820b282a0d5485485110a2e20dc1dd8cd719aa1ddc06d900919a6425c0cb45b38216333c2068cc50c6216541ddc10b199e12541dd45958216333c0378cbd01f2007c06680db0196334c24e849919ae1d04668440d8216333c0378cbd01f2007c20680cd01b650c46698cc905d642dc865849919b6335c6688cd90c561d02206c40d0775144e24e84478bd21732206c10b27fd0eee0378cbd010e076407c80b720410e5e24d8cd286d71a9c66d41eb806a036c72d84b919a2118c719410b8216128c66b806f197a120c0f0849b19a6036c07c80b7093e33440459020821701bc65e80b7004e006420284070a2218a40858cd303d631343c7935901de330403f81d304c6433c66241eb83d63324013840509da1444203806f197a03e41b5852919ae07840a68f7b286218a40378cbd016e4c2c662863d021e336c65f849718b10dae0f58cc92862009c2028cd506d63dec38e8cd9086a01ca0f5c10b19a6009c2038405003e07ac07a90b90a85042e01384070c52101405b80db0776335c2948cd5076a31341cb836b086233243a68f7b02163fcc38e8cc5257601b21cbc027080a0eec66b852919aa0dac7bd84310e3a0e5a1ddc0db004e101c314840509da14440378cbd016e03e40f0848902a6021c7428cbf198a043c31e4397a86201ca085c1eb05d6042a1b5c06f197a03e4288814e83d701bc65e80f9004e07ac17582ed05d233146658cc7080a101c28886291c3e0d163a58ee283d701bc65e80b701f2007c0658825280e03340788cd3189a33040e9814b20423dec000871d2691042e9f48cda8107128c24f8cd70af23342037ccdb021601bc66482e905d6331c66280830eee07ac3148ee283d7020c3bb810b00de33241758cc505d2331c0f58837199d07ae08580c92125020e0848cbf021601bc66482ed19960ba4663835505d6331410581eb019202dc07c80272092402414a81970cb6198c2bb846119a101be085806f198a0bcc75a406fa86207ac08580c9021232fc04380b7004e0d1466b849700de31340418ccf205650c440c8cc705e242ec6654083a86218c484c8cc30f16020c669406f83d6042465f8087016e01bc6678631204501be0f58109197e021c05b810b01920dac037910519b214c421a8cd480df01bc8528629070f00d4694436b804e055c2024345804e0d14245849519a6144c6674345a86207ac1a28ccb03d6042465f8087021603240139159072d0d16a1887d119b107ae08580c90182042465f80b7003e02b405c81d103b63304665878f224e0bcc66d8c4d199233140f58ccf22422ffc20f8cd3174233520f5c3bb19b1042e0848cbf004e07ac1b58ccf021607748ac8cd68217007c0f580cb070e33046488cdb2832332424580cd0216332c1a28cc5021232fc04384470e7d0e1e66d83870819144e29e8f42888f0dac66781eb004e40aa206c109197e07440f5836b199e009c8158345198a042465f8087016e007c0f580cb019a408a1b5ccdb003e07ac06580cd068a33140848cbf010e02dc318849506d633040e8902286d703343c78c9103fb407c8908c4c83d70d14662836b03d6331c2418109197e07f466784a319ae07741a741fd881a334c1a28cc506d607ac6638cdb0416120c0848cbf016e006472e86310efe20643dc81dd03fa335c1d484a119a110361b581eb198e120c1a28cc5021232fc05b849b093a333c66d8cd70c62077440c436b868a33140848cbf021a036c6698cdb0936127424c8ccf19ae165466886310af20dac62680d719822e8466a841f209e2f021b5ccbf01b6334c24c8cd1093a335c2bc849b19b6190c3c78cc101ba332466280db19a6126c6678631143e09ec4a28011198507ae2418345198a042465f80b703d607740e88cd71982128c24e878f19b6333c6698c4d0c62407c38141eb89060d14662805d021232fc04380b700321cdc8228ff32086336c0f5849f0932333c66986311a3a07f624180c307ee207c20b8c4d27a6403a0f5c109197e021c05b8483068a331402e87352026336c8229043018603e400c802519a207ac15683531c96335c251849d199e334c31883a921560fdc6268f4902aa403a0f5ccd119b6120c04380b700ba1ce43e4904520861cdc3fd865b0afe07ac2bc8cd7094612746678cd30c620ea434c83f7095e110a0f5c483004e00642238445074e) (q (ReplayFast.packedGroup 6 0x334c2ee8cd90d46036c24180c300220bdc16d86b110be1c3c9e88c9c80bb01746628f69199203b485b405d8f1e33041da8cd700ba332c1ce83b519ae017466586ef0f1e33040eb8497286a018407690b9198e3b8c40c877b0efe036c3d587a319a61a749ab86a10cc6134c66885d704464fca02ec49719b21e3c660880f19920bb4a0340118f1e33047b48cc900ba036c669801101562092008cf6919921e3c6608011280e02ae17694048023333c7b48cc904f6330c13c8cc519b2017406d8cd319b618b4730877f0f7201bc24c849d19a2335c69088350a2232f4008815e80bb3da46648279198a389c66d8cd91ed2332420e9407090609e4662805d04f6330c3c78cc10c5a398482980ab208a075c66b849d27de128c66992d319a902ae66c8cc50c5a022c0558cd1093e190a20ecf69199209e46628cd90f1e330416982ed05d2336c6658cc70c5a075440c848b092e334c20e8cd68b67121c20791328b2b075c660429199921aaca18849f19b633442ca820d042a330c1488cc68b2b127c66884a319ae336ca18806f04e61654a1985178866145a2cac1e103c64e1228bc05901160b6c2418bb5214a327401683ab1ef110361fb8cd70912036c35d8cc300660d5424f8cdb19a2336421986a300da396c38b8721199a1d143e983ab097a176466a84090a2214c465e81e102a10fde4568cd50dd233621aad0b705bb1aec661803301e2330407a8cd300d2033403783551e66331c0358cd919b60b7439084331f0e32f43e990370572335a1aaccd901e233041aa941b19790d5606680f519a610cc35d8cc300e61c5c3a280f119820b748088cc7197e0e6c6a8821519960c1418a4345a862413403942f5a18e3362177cccd006a10c41b58e5b282d069e65e81df113102c63018624815f324487f40ad9ec63132003d4311992036c6698069040620946678421016202bc65e80ad0a32335c8658065198a18bc0038258815b32f4a188cc901b6334c0348203104a333c21080b1015a02bc0d38cd721960194662862f28161edc1fb41a7997a50c466480db19a601a41018825199e108405882ef034e4aac032862f19890bbe21087b50f723dec3909047000601c2101cc4d2862332405882eb05d2336c6628cc70c5a3b8c1018ccf0842001a101cc4d286233241758cc519b618b41748cc71dc61dec3d587a105da332c06b8cc104060bbc0b682f485df01bc0af85110a7a335c3778e490b6e1e7c1a985770215080e65e943119920bac6628cdb0c5a0ba46638ee3201a1c5c3bd8f7b05da332c06d8cd3015a1c148928511000601c421690d1199907f606b8cc101b6334c5d082f4834f033406d8cd32862332466d88250196333c24c80b7075233420a6d3e51a1d042e0d38cbe816f108462a406f8216333c9008cdb029a0d1466b801f06aa33248658cd30216333c1018cc50c621034177806f197a02dc1dd81d319821e3c0fe43558216333c1018cc50c620d1466b814d081a0bbc0378cbd016e007c1dd81d319821e3c3a18c4d17fe334a0a6c2ef040633140858ccf00de32f405b8355029a336c31893fb19960bb41788cc9198e1e2c7718cd30efe1ee469093e719a23d1c666414d85de080c662810b199e01bc65e80f9015a50c466482e9029a336c663874d0c6250ba1aaccdb0a2e0d5465f834519ae1624668857705de080c662810b199e01bc65e80b70c624fec6928ccb0cc60bc4663451785de0d1466b806f197a03e4056943119920ba40a68cdb198e1d1c3e0859485df080c662834519ae042c667806f197a144428b8cd505de036ca18840d19a6332406485e905d2173466d8cc70c623b8c6e8859485df042c667806f197a145c66a8511040633141a28cd706aa32fc05b801f05de074c660878f189a336c2d9874319a6407c89045b38bd6030406485cd03320802177c51119b60bbc0378cbd016e03e4810810b199e080c6628631068a335c1aa8cbf004e007c044808b0156331c66884a10b12118406592770cce465a177c203198a0d1466b8355197e042c667802701920bbc044808b198e33442c4846119b617543338631232e02aa177c203198a01bc65e805b016e41148298cdb0216333c05b863104b1080e10182eb19920bcc66582ef0bb516561aa8cbf0216333c2bb85891f063342177c20305de331c04480b705d63324a18806f197a016c1798ccb03be1ce43e48cdb01920d1466b8355197e042c66785950a22145c66a85eb0cba173466885771f05165610182eb199250c40378cbd05e6332c0ef82ef198e022405b80f902a5080e66d82030b2a042c667806f197a03e42d98c4d0836177c31483fb0f6a3dec0a74693999e106c03945df8b6631340858ccf004a09bc39186bb0bbd080e2ca8203189a336c2d9c10b199e009466c942107de3322101c10b199e01bc65e851719aa14442ca834519ae10341aa8cbf016e03e42d9902103a633042f5865d19a21a4c0618cdb068a335c2f585950216333c03780250d3e09bc3918b6304051a7e0858ccf07520d1466b840d0c52500466c46938216333c66d801f19fa3e3a32ec4a1275d16ce0858ccf08360d1466b8355197e009c045800119a201b4250858908b61c842e684630fa6175c25b4595868a335c2068355197e042c667806f197a016c05b801f19a61d0c24e8cc10196074c0778c4d0b2a) (ReplayFast.packedGroup 6 0x14c429e8cd519ae10c42ec83450f9e0bd202ec00f015a333c0ef81e300b9003e0858cd30172001c05b8cc505ae00446269431001e333401a8427031a429438b800b2285003e0d08cc70216334c05c80ad199e019c00380b7198a0b5c0088c4d286201641d5800f208a022c668849f18f6032c665808301c23dda041c0ad199e022c668849f1ea5003e0d08cc70216334c0568ccf00ce001c007840718f6032c20280e11995003e82980ad199e127c668808b001e102431481d4801f00446268059000e50c405c80b7198a0b5c0568ccf093e334404587312012068466383551996069c37686a906a60da41298cbf001e020c0cb41a78a22001c05b8cc505ae50c40088c4d00b202e40568ccf093e334404587390f461ff40858cd319b61a9c7f482af0946335c06481a1198e345434d8cd50cb61494297894e834302e400380b7198a50c41a7418d806a109c8ea410b815a333c0088c4d000e50c408586291eaa333401a818d217a1f0a0c6c0ad199e126c0858629080e0e8c677818d19a2336c0338291034e31ec6638663017201bc7f684430aee118c8a9820b19ae075c0ee8cc1197e06fc0d0420b8a7a17b4678418f83a63302085c18d19a2336c0568ccf0936019c14881a718f6331c33180b7198a082c05c800705ae01bc77187770efe41243e087a3052a1a641a986a109a2118c2228577031e042a148c18d19a2022c0ea8007016e331416b9431031a33440458011189a016405c80ad199e18a47aa8ccd006a3f9a0eac0b9000e02dc66282d72862408a0d3cccb0936077c0f181d5197a335c66090d30a7a17b46ca85d2831b02b466783e70c5202dc0568ccf000e336c0d38ccb0172331416b8011189a50c47bb851127f632f4298853d19aa335c0f18cd9086a06320d3c0ad199e0ecc24d80b900ce00446268007016e3314a188c7b198e3d0c1f3862905223b8c8428ccd201a00d438b884f0856335429893a7197a078466b40b9815a333c05c8cdb0922505a05cc0ad199e019c66d849119a2120c00380b7198a0b5ca188011189a02e40d38ccb18f6150c7bb40b9815a333c03783870172057a1c3c0ad199e01bc9fa8163017314f466b849719b502b6037839d017202b41c3851102be4fd40b1439d816e33149d28011189a001c16b943103fb07f466c439782da057a1c3c397091a124c668838719ad0e5e00380b7198a0b5ca1893a507750e1e1c38cd3093a00446268397082a500c5d684ce872f001c05b8cc505ae004462694312242336a056c007016e331400880ac870f001c05b8cc5002231341b2cbff19b502de05b82f319960d561cc800685234e343c940b780ca0a44669902919a20d5405b8cce86ab0a446698065219902de0088c4d1a3233641d48007286200446268cdb218602da148c065000e0bdc66c80cb06aa0a4483b8cce86ab00446268cd90866001c35584a528620bdc0378365199e128c24f840319b61ac466b8cd113ee099412f816306aa145a1b2d077000d088e16a8222800f33240038cd886ab078465e42e588e2134212ac4a5084e119472d83a723aa1a1c38b87a90885080e21885d91956475206dc7730e3d01c603380ca800f004462680070c5201c4662835501b6204466740db80223134206839680e331cc003c007002231340338ccf0842224c003806700ca018c885912b000e019c0088c4d199e1084443400799b60044626800700e2331432183a52172032c663820305da02247718ccb20a6403438b8073002231342168435199a335488c94271a2e335a038c00719b6004462690b704aa333c803842101b6334c24c849d19a2335c1d480b70f721c841728fe3198600cc03842e5802231341d480b70f721c8421086e3073a01c206dc011189a108403780db070e330c7f1820d0dc631bc66685b3006a1ee439091d484ab120c175806f104a128c24f83ff0806334c66b8cd105ca00b47bc826904a90b960458011189a0bac4128cd308661a8c06d805923aa396c38f8721209a33343fc87d30cb240dc25e84b90c2a33042eb85d908c60f7466a84ff0ae618f40b68cbd03c242947a882e11996331c19c83650721001e0088c4d05ca33141aa82eb0d76330c0038387199e20942068cd2876b3f3c13743878022313401984a919a212649f88cd285cb336c0088c4d05ca0e9485c80cb198e080c771900d0e2e0e1c667849503f90e1e0088c4d28120044626838700d90e961728011189a0324241800703fa333c41284a3093e334c66b8cd10d4610cc872872903ba078c1058cbf1996331c1b48cf7040e330a0fec4210e05001e0088c4d03fa001a1cec011189a01bc0018035006633346618fe3041a31bc19e92248023004466d40aba55a332a02ed411197900460088cd900ba18a4316862b198a333c1ce8cc326960304055439d99b201743158ccf0c5a33143148011073a030448c826e873b3364008805d0c5218ac667862d01563312111c2b105f902ae03f8b7d27b901760558cd319b2017466780111fb2333420980111fb203bc66c8b7f0c3627c474f89f2815701746678cd907de332407686a300223d849e883a480bb01740558cc90f1e33042518cd70936334c2ee8011044617d45134223893e334424d8cd30186004466c8f6127a2186c23d8c9d1d3e27fa055c05d093e3344045878f1982128c66b81d70936))) (q (ReplayFast.packedGroup 6 0x246634083800e03341b5822280e7001c64880c1017e0044626806f041a003c66685b30c5209bc3918cda80db001c0058cbd03c2335c0ec8cbf07ee07dc31e405d800e324400980350e3e1fe43c8871720ae002c65e81d9197e00040028cc5001a000c66480cd0182004462688ab198e017466190a10c52336435584330cb21a0c17e405d841241fa009c001000a3314006800b197a001c0668011189a0164816400d80de02240438cc7197e002610a814c800b00146618207228a00146618011189a00cc00380cd00d500160048cc9001632f40038011189a003400281d31982324401a87170e4240343e9801306ca333a009c007001632f40e98cc11922078466b81d9197e030c05f8011189a01bc0fb801300ba33341b581ea80bb01541d5802b040a084412d853b0c521c6a009c007001632f40e98cc11922078466b8011189a109c2188013199900d6003800b197a074c6608c9103c2335c0668011189a4c440398ccd203e10c46678013a2323352002c0091992002c65e8007019a030c0088c4d00b2201c8228fe71eda1c5c82980050a2201cc12d83f10c5250b2006c00b197a001c0668011189a02cc8014009801632f400380cd002231340788cc103a6400a001c00b197a001c0788cc103a603d466980cd018600446268059100e3f9c38b8003006a01cc0a98ccd083614448b18cce8003002c65e8007019a00446268ccb03be004c0058cbd002231340038001199203c4660800d199603347f18cc30066405403580092235000600380cd002231340058cbd1996077c00080138c8e3312000c00d001632f466581df0022313402c8007019a000440387170026333402e802d0066330c1068007018202fc0088c4d00de09cc314802b25aa0eac6688ccf20aa336202ec00b197a332c0ef8011189a016400380cd00023f9a009c011189a00d400940019996002c65e80010012446c009c007019a00440358c4c801b002c65e8ccb03be001c06680bf00223134037800d198a004c044808b0012331c668821500ba333488690ef1985017600980090002002c65e81df000e03340088c4d00ba332407a8cd3084e3534036405d802600240058cbd03be001c02e8c910bb501760058cbd00ba1d140a5405d8022313438b818c8027002c65e81df00223134041902f1991003e1068c6e801b002c1288346801702ac6628e2701563314009900d00ba40946638007001a02b400786e5015e03c466080cd0022313402c82530016201c39981d1284902be0039001001902b60558cc5002640348128cc7000e00340668011189a33dc6618e27032902ae02e8007001a03c4a0e405d80ba02ac662405d80de0574003800d01e2003c008805d00261ebc003800d01ea334c00785110022313420d8487274a0fea055c06f02ba00340088c4d1fc6330c01980070022313400682dd0c5203d466980f1001e1444645805d830614c466740138e2e001c00680f519a6003c0668011189a452c66a85310d250036007800d199e14c466a8011189a0174218801319a50176007800d199e14f466b853119aa00446268cc9068a1f3c0098cd30912176417a40139992001c0798ba4801b332402e8cc505ae003c28880ab0e2e1ebc806800d274a096c00983f8801b02ac38b8cc900ba331416b800f0a220044626841f19aa4e94296800d19ad02ae0088c4d000e0334039841b015d0176664805d00de43dc0ae405d9992003c00380cd018202fc0088c4d00de05640558ccf0a6214e42a0853d19aa3f3c66b82730802336c0158cd9092e00b4352820300b902ae00380cd002231340558717053d02ae3d7800f02b2332428880ab19ae4acc0088007018200343148270801b124c3d78007019a0044626805907f60ff420d800d1922165440340ab801e144400380c1002201bc29b853f05723f3c648901f04e6121c31483fa801f01bc0b180ab1992003c87b8cc4801f003c66793a50156332416b8011189a003c667806f02c6057c9fa8007019a07f2055c00f199e01bc0b1815f27ea001c0668011189a03d4669841b0106332c19f8cc500e61c5c806825681074f7c003400f80de058c0af93f5000e030c0088c4d001e0e5c8b1808301ee11049fc408380de058c00380cd018602fc0088c4d01ea3ffc6648f4319de30bc16c860b0dc602ac662400f80de057c0038011001e01766488182801f336c66a805d19920b6c007405d802201bc0af800701e2060a007c011189a10c4252806f02c6057c9fa8007019a030c17b86a701ee07e49f180730bb21c5c66b87bf0ba61bb436f83990d3a332c314833b248d001e0088c4d00de001c0568ccf0216334c007805d0946335c66d81d703c2330465e8083072e335421885d927c5020e00780ad199e01742518cd703c2020c65e405d80ba042c66980b9015a333c00380b7198a0b5c0088c4d01c21c5c806825304b2001431493610e363344666825519b5038602e810b19a602b46678011189a0634285405d8216334c0568ccf00ce00446268007016e3314a18805d199631ec66380e10c523b8c8068717032e14c48a58cd4832f02dc66280ad199e019c02e8ccb18f6331c070800f197a078466b85350a5222bc06540e1801e042c66980ad199e00446268007010632f40f08cd70a5233547a982ee8107042c66980b9015a333c0038011189a) (q (ReplayFast.packedGroup 6 0x201442087e3105620fc3cb854115da3efc31885d9068e052428e85d30d7a128497981850b2517664e682650bb118c626b915f015918be5ae837b07022b645768541100620ac2edc9cd239e17665aa85b39f922c022a0c06d168e22548e5452f8aae2c0228bc06d168e46d4484852f16622d742a08a4f0d062d3c28b859515b1145e0368b4716ba3f144218805112a145a2a0cb310a5e24244e6806d168e2d741838ad90a8216561bd8381025a0c8c57645418d6a12943be452f96b62c040368fd1168d125e134821e80db24242d98b5d0d9e12fc2cb852f16b61764591806d0a9e176c2b488271662487c79c84d9037a27342a0918106f62b640a4862e80db176459185b316ba14bc5ad84bf0b2e220c2ca8b31139a2b641038b5500da1a2c24b45958bb22c8c2aa852f139a487c2d98b5d0a5e2d6c25f85971e761a2c33f91290b2a2d522a0cad9139a16cc5ae852f16b612fc2cb86f120d21a2c2a045d98a5e15ac2ec81330a1e0f6c89445d98c662cc42ec856b0c622b644e684bf0b6614bc5ad88831c6e1e2428485d51e6a032412e8e210cfe2f9c1ca463395b227342b585b3097e220c2df84e1040e19649cb463195b227342d98b5d097e165c2978b5b1602487c2ad81bd1e760dec345862f868e09945aa45d98ad618bc097863115b24d4c2d984bf0a5e2d6c2fc849d0baa138c44087930b2617640a346318c5e04cc2b586330c622b62319cf4f0bf118c6318862f02ce15ac2d984bf0b2e14bc90f8b0116ba220c319855b16621b942708549040e19667a985068c6706f41cd8e448c6315ac25f849d0bf118be2b585b316ba12fc2cb852f16b6220c3c48d8d0a1e14240c1817d16620ebc273804926e600ac7ea901916aa01b434584891e7518ae1bb85f78cfe293a2efcd9d0dd516de2b58fb48b6716cc1bb8a4f0a5e19fc5ad45b395b21b7c25f85bd0b660c8c1c583490696461c7d145b3897e16f459e89870b822cc426e86d30a5e2d6c2cb8aed031615f43f68b011056177a285c601016912fe48485b71626142c59885690be212fc2d9929515b116ce56c91f102b23cf44e6450b95b2142c5ae852f0bee209c79c8b5b0cfe293c2d9852f16b6142c5ae8d010c562d52316c377130d18ae894861ba38227322fbc50b16ba1b5c2978b5b1602177e2ad918c8bb714bc5ad854f231a2c022ecc67f17cd0eee2b583ba8a830dec1c085408b6f14bc33e8b5a8b670dbc1c08aec8b2b48ac527450b8a161bda1ddc1391b1a13841dd85068aef10247894551a29e06da2a1c4c30a61150657691cf16a914d691589cc8a5f1ab426188830a5e14c61c686ae8a5f1ab426291d28a2f023c4c3450b8dbe2b6225ec38f0eb112e60c5838105f912a63418a4e892f41b479d449387aa06da244c55b1601020e0418f0a8907138c904914888cb339426885f0888b0f741f1804f08f9110e04280592069110622981a2883b032c2e485910b1a0a4c36086c523321bfc4558670881b1b7c96543ff8c12183415643fb88a63c1c278813f00a6012c6ee43f987f2156c49643f9923e155449043f7811241621f7c7571ac50eee2f8922f0be50e962a4810125050e8e1a5834d05e60ed21cec31b258d0e5e0ac8fdb02ba4a8c97e419586f606521c3c5c709d20b2a0f7d061108645ec26c85510dae1684830939506d622743be8841105a07bc3f1874f0a361f4c24384b886d71544452436596622bb41abc38120c10d560e6866e86a714b40b0434f860e1aba1a2c4e308a63c1c2864341a2824bc219dc6db27b50ce636c86b70c6d0bf67e2883f0f2e1fac932835885eb01ec20242ef8036009409f42dd818207ea16dc02500522f8c3e683e2857f2bf457983cb15e90af602982b48573013c15a418985e60e42045c08b03110a7e3118f00852b16fc2fb849b0a950a462ad83f10c663f2212dc1350a121b2427284e724be0cda12cc31b25ee49c212bd2a30ace4e5c27082558c7a4972129c14720f1088e03d8408841713c42778f40840f1b841328fcd2522056498086c90d8e151c2a48f250946100406592b705da01dc0ae827c840b09943718fcd0d8e4a12101c6850d022a9a0fec59d1a6615f2001c0030cae19543288c4083ef00a485182aa83d7114c33641d782ea41d20eac025003209220dfc0470101069e59c8683148d06861eb850c832f0c6c0988336832b0a241ab418f86360534096418d8c16100431f415d80a2011c0bf414d86da0e52085c31b24b903861b68f24817f009c00e813c817312840654005800a342c67d82b11a0902de2cc8c228167309c6078c30815f14342b840ad8d821b241a540ab87e218e2041c92f084e3282039c57f26f219a2037d3db1282032a036cb550c9a2d6a007c065001d01769da808e806b13849d0402d8ae61422009c4530cdd00460158f3524d9003623c800b88fe002607480a0800f1b1c35f8348800b001474782b71ca9001615e82b31c9d000e5e98bca800300040018cc8800300040029413198d00160048ccb000a33140058cbd0022313400380cd00de08540a68cbf21ce00b40198cc304ea0afc6b94009a8460002002ce270001000e95980018002001c9fb883b19a500060058cbd0026063c00980350e3e1e4438b87af001632f40ec8cbf00020014662800d00063324003806f1922017419c834100da333c0398cc30106) (ReplayFast.packedGroup 6 0x1c6e1b7837706e61c24295871a8e7f1e2427486e50cb21524080843a8e3723ec2b3871b1af914ae1b9836f0a560f4c39f93030e2d1cfe29583d506e61c2447d452b89d20ddc1b988810a1a159c3a186bf0a561cfa3a1c36f06ee13a428688810ace14b43aa86011bda171c3a1475586ee0dcc89e93828e870dbc363860120821d061a6874106951cc617f830501951c26274837706e60dbc23187090e624c0c98e87170e8622042868e770c4214b412991b9246a3ee238bc5671afa1c5c35d80c71d251d0e384873107b64c741b7837306ee118c9da87550f1214b43a188f48eab4c741b7837306ee094c2828545246a180c9d188c88e97468c4a647438dca13a488892f1254635dc300834d0e830e5413083a28e7f44f49c5813c8a8b13a444b84f70a891ce679992c88e6f08dc313473589d2440c9e691b28e631c2433b837300ba118c96c471f8a5a37b2384c68106e61c7c384856912091c2638f854f0e121a041bb837306de2ba49da8afd0d022d4c4c18b43163e07b425683c507021b3c2f3877d1002165c3cb87d7112e13e40c286bd25e514b629684f7112d1ca65b38b888e3f0dcc340867d16a21c7c2e285b90b8e0dcc39085308e4703bc13e4721818e3a2a38fc4e906ee0dbc44b858d09ee152c2a383b3093e3e02384c46306ee0dcc1b787090f121c6e71782528e2f4b442dc919e8e13159c34089048e0f0e040de4703821e069226ec4dd0b52146a378c6d309ba166437592530a351aee0928133005507c60e881f08d6f154c8bd469f8dae47fa34ec419278d1a6e22793bc811302249cc45b3804a16ca34cc6c525d916562ca8d948d270cfc0c4418d8dc20632189c27906251a1e0b38f8a8ce318249cd46678c1a4e0232ec21326dd19662b393968c8b1b84322462d80ca229a315c6dd24ad186e27093928bef03a43aa45dd863648fa0a1cf950285176e19392ae8917122c92a45d9841e4b722d9c01925691656741925885f7125417d45418d9e308229ac325241914be32a91ae8a2f01447de41f181a207c2244c2eb19f910ee09e814100a622021b2c04f075a11d41f042e589320b9217bc41327c107be36091088107020c497841f082e104464b4083810607bc2158423193d07be77c84311925020e0418efa83371afc363822282f704d46be405d80ba05ec29a848916b501760368b470a2e2d7402e85a11662167459e8ad902f624246f88b010caa186c5a7405d82f61ba45ae805d00da2d1c0cd8b310bc61b3c3ff8f390dea165456c419b96ba01740368b470bc607bc0cd87fe83df14445ae805d00da2d1c2f188030ffe20ac79c8ad90bb60d920bdc06d168e07bc598855905ee2d742d0817a85ef07bc59886d300da2d1c2ac805d09aa165c56c86df0df601b45a381ef1662156436986eb10661e9c29a8b5b06f610ec02e888307422b6417b86df071e3ecc9a6443b80ba01b45a381ef1662156436986eb10622014589929d160107be02e806d168e07bc5ae843b1602158c56c89cd0a822c4c94e8803105614ba2a0c53516b6220c36e925723ca0e3c7d980ca895320a426d9070887701b45a381ef16ba36545aa86dd0df6165c02e9335160107be29a8b5b00da2d1c376851703de05ec2ce8b3d09d210ec1c093ab15d910ee0368b470dda07bc02e8de110661e9c41888050a6a2d6c1d082f70bce129435841ef8a2e01b45a3855f1646242409c8ad882f701740368b4720d63782034c2e107ed017602e8b4f00da2d1c0f6898706ee12a202ec06d168e07b44c3853516b6023c0368b47121201a459181ed130e04bc580805d166214d45ad85d911063ebc5aa85b3105e209c3de87e10a8205ec28683bd07aa3cbc589417b80da2d1c26b84e31f82166459e40698bb214d45ad805d166217dc3eb806d168e3e5c1de81b716aa16cc41387e1105e1ef427a81ef0b422d742ee84fb022a1364369890903ca2c042b6854107e2147c21d814900d205ea02ec5f70fd61f5c29a8b5b0bb201b45a381ed130e24247db8b230c562d542d98831100a18b436e8b0100ba2cf426d909f077a0f14589862f0c67165c37b462f8bc23f5c2bd462d80da2d1c0f689870a6a023c5ad462b80da2d1c0f689870a6a2d6c4418faf011d17de2ec806d168e242429a8b5b110620a441f85b315b22d547d78b5d139a0e6c10291468bb301b45a381ed130e24242ac855f24c62cc2297c53516b6220c6f08df70a5e2d7229ac5350d4244a229ac5d916aa14d42fb45d9a43a01b45a385d91646157c6fb8b01096219fc5278831100a179c0f6862c8bb31a8490f85d9166224242b3862f0d4200d489445d980da2d1c2ac86d30dd620c440285d90c56261a2ecc06d168e15640f685d88b2b1654484462f8cfa2c4a2ecd17f0bcd11b62e486f683df2c8c59884d90da601b45a3855f03de178c40088030fae20ac3f18f970dd6146c2098b0083df2cc4369806d168e455c0368b4707362b645988b2311061a8423680c9018607bc5ae86df269a1bdc86586ac89131504580446d8d422cc4591806d168e07bc2448b5c83df1b4c2af8fc503de1df441f846d263d122603689cd15b215b4244454191061944297cfaf16a9145e2cb8b5d0d9e145a244cb3109121b7c2978265248114be5808b3116aa102c746451780da2d1c28b852f15b201b428b85110b9e2d7431786f51086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c1b783770346350c03182af05ba17b40fd8f730eca0e546bf80cd01e2318445d8001090e359401781db05b21c6c3ba846f1af100f61b7837703460dcc0a086ed11ee24040c58df9007a0b743b28741072a22ea01ec36f06e60ddc47b89010316068c0a085f918a2213416382cf059a03a406582d31baa37f46f48de31bb6037401e820900be23f40f38117011503fe1b7802106ee068c1b981410e0e1bb41a082e10a221c9c79283950d520bb40fd82d30bf23144426866d01fe23dc390818b0356251c70d8e470cc638e207fcd4f1a8634d46b28d851af2021c0e880ff01ba12440a9472786de00841bb82f9034616fc1b981410e0e1bb41a082e10e4e17e40fd80e511761d061c088f688df118c2378c7f1ae11c6e233871a8e4f0dbc010837703460dcc0a085111e9a314442682c7059a03a442580cb05a619b43938d431ad236146bc891b1ab91c9e39081ab1c5238e470d891b1c8d1c866ea8d8f1bfa37a45b68e088e3b1244723471b890a1dd2384c3991bd11c1e1b982f90b5b170448642f985c20be21fbc4e11eae141a170c37706e622d42e283730aca00841b782af120223f447b88f909b60e040c582fd0b2e16b42d588f511920b84294909f077a0f1c39b890485c30dcc1b788f7070223e40f281e905c23f7432b86550ca2242c482890723de1542170c37306de23dc1c08849055e0fdc414879705c10fde3678373231a0d3c48542e1a5e60d6c18c82e10cbe0fda382c7d71b1517161b990b5121914a60c587d50fbe1f743f487950f4e1d8c418858106b20d6c1d081b50cc21ae418c80d3231a1e321a0c37706e622d217cc377052f33940fd85f284ab41ec97942538d520b42049c0d10125020e0ef870480d70e044c84031a79a3ea40cf402180621b942748529010605642a4836f06ee0084035829706e64ed42dc87210b8a1c2412a830925b214c4129425586de0dcc1bb8021006201ac2dc80830dca13a429481590a920a5c83c82550d8e0ecc9da87210b8a11741a08531225109561f384e904a90a5e2e285b9276a1b942748589279a067c6f9807b00323fac300860905f20ad479290810d5e134c23c8bec81070dcc46483730e1223ec03585b906ee0dcc010814106de00c49da85290e421b94274869b010648ac29a87070e361c742a4829707c64a8c015847f215a3e4214bd22b052d1c76915815b00560a5e11a93bf052d1c6e018808304ca01ac2dc8373276a14a439085c50e620b3c3a4828081070ddc1b7869b00d616e41b980310a52171401086e509d2101c2a484f720f207fc491814111f2020c239cc511169020e3a4847310ca020a38cc7491cb24da4240470789d2182418493cd1be514a638c836f06ee14b42a7806b0b8a165c01893b50dca1c2427483730a521c6c88887410e624f3483c870706de44441bb869b08a64a8c21d809f046a0b42383cb0f15e61954383471b8a52008403585b90aea1c641b783770a5a171401893b50dca1c2427483730e824f3483c89bf06de44441bb83730d36114c95180a7139a10ec04f867516a20e3435a82d10786014402381788a530dbc01886e506ee4ed4035852d0a5246f43638ff1261d1c661b783770a5a00c49da86e509d2444438c86c7279a0c9419390790e364434311471b8d8e1882383cae10e0e2c5a38ccab10e811c5e363874080d700c4372837706de225c27b806b279a0d2a2d1c675139915165a181ed13050be631e835084a72c3c114c67b1629029e339805c80d700c41bb836f112e13dc9da86e5072a0bcc9e6834c80634ed4157836f06e60ddc384802105f22b1c1c9852d0a222b3456e8975159621ac1c0869b0e2e2b4c0f688f51592094c2d18119014e05dc2a28031275a1d1c7bd87250e3a0804066809b2182024c6294031855e318c01887190e4a207466e82c7059e368c7fb8d9a806301ac01880cf04511516157876d0ee21c2c3a287270e324eb4631881d006208a666e82cd1b51029e1bb837312ea2b3408c8d930452029c9d6422986e62b2456689b902f201dc1148615078e0f8c7124229855e2b5411482371c15094e1b983770e122b2c1b7825308a601744dc86750ce62b542a28ada8b471b3c1b783770a5a153c1b98d471a6205dc62e89b90b46165c0de84330ef9168e274851106ee0dbc44b82cb1ad608040cf85a30b4a0334182912f01f2054c6b082d51ab11c5e2b488f48a8b1cdc18384710d690be638b836f06ee1cd41c980210e120dcc17c8acd15ba2b1c1c089b90abe48ac56b8ac90ca23bd217ccacb15a61a6c17c85b90a891c5e1b987170e36386443485308e8716e48f3473f83da135239ac4e90b8e440c36e84f70a8d1c6e1b9870915951c5e56d867b15a914ae31e834c88771aa48988346852f0a5c4ab867512b5008629580210e350a5e33d867312a9008670c837706de1a6c2748373087623d44dc85671afa1c5c115850704a6008423a873105a2085414b8bc704f910ee70c837706de1a6c1b987430e2e23241b7837306ee1a6c70c87430e2e13a43aa85070f121cfc21d825307ce443c13287348eab0dbc1b983770d3638643a186e509d214b439a806504c209946f685c70e821cc406592a300ea482414347358d361c5c37284e9069a1b1c19387352776444489181a12412011414147438dca13a429a83251f9e101c1a6852d0e7d) (ReplayFast.packedGroup 6 0x7e41e18c951c0a152c99e8f6f03c2497402c815105e637f43a78395091e1ff49f6403d805e15a401d836f00420ddc0d18de907320e7c6f78dd50786447201dc02f0ad200841bb8373007a33942f98c950076035c1f9804102b205ac04480831d8e3abc75e8c8303c621348148ad115ba3424169805a811300bc2b4803d0082056401d802106e6020c0498ec6810700bc2b4803d0082056464a8ce50106355493a84c306e62b2c33e8ada81070dcc041404181ae00ec0178569007a325467285d700421444157854b1ede126c02c808905820b3416480fd05a60bfc18080cf00823f6423f8464819f03fc7724041830a1d4408281530412037471f8dc519c231a4067804081bb1d1c3a790490ffa0a3406e8ef281fb15a42a5849b192a032a06bc03b005e15a401e8c9519ca175c010851106de061c2a58f6f00b2022485a908081133b1c75e80fd1b5900ee0178569007a32542f98ce5030a175c010851106de035c0c3854b1ede022424d80591e3236fc63d81dd1c7e3a843a6874f1fe61ff485a839505e639fc01d915b1e3a3b8c34785b4830f0564066d0b50725022664a80210a220dcc99e854b093631ec08281871b8a07742bc848f01ba1fd43d59009011231a40b88d35019a1f1c92e8ce105e61d920c3c511192a152c24d8c7b020a0b5415781d91c7e1d1c3a78f7b0e161ff406e818718b202240698cb51a5605c41678d811fee054a0c3c4911e5104167548da701fb077408240d7805e15a401e85f30bae0084288837701ae2134163839901f9054e7348d9f020b15e42478ff91c7d03fe7508e631b7e08249ec8e3e81fb3bcc7728e9503ba15e424785b10fee1eac81380891c7e32347b98db081af00bc2b4803d192a17cc67281850bae008428882af07323bcc0ee80d71b62152c7b78e3f00b21d3c77287fd01bb15e424785b081af34440ac900502d622ec8598c8c819b3714049c57915a1021e11582350055016e2d5844280b340a46e98f8c8083021c2bc848f249e316402c8c68807b00f401785690b8217b4049804100b603341cf8d08819b0dbc84080cc80b700bc2b4803d0bda16fc2e0837706e60dbc16680e901ae018402180cb01ba4f5c0be815900b50376013815702fa041405d805b872624e2020c087004214441bb8373055e33d442682c7059e17dc71c8e1b1c1e38c41048041074e035c06e93d70d0e03e46cb805b22aa38fa06ec08702fa353c29e80fd1fea38d43b6805f0e01035e0c0818302ae4f5a049c5ed0b7e17042cb803d005e15a42eb8092812b3e549ea409386ee0dcc049817d0302018402280ef028a009c08280cb01760dbc1c98373012a26e205dc6e51fde35da049c373011a00841b7818506ee0abc0ac815707262b344dc8ad1012602ec0d78c510c324f5421e846b01a311fc56540bb80c60abc8598c7501de032c04ac2ff1271024e0d681d101a207c41e08767006e1c9430c846b012900f6017856900420ddc1b9836f09c236341dd84a7024a17dc01e806302b214fc9b586bb0a2e086c16890cb01070bfc4dc403d8ad2129c1dd85ed1b1a051c09290b509c214440c08fd9007a363c6ea81d301ae14ec7aa86290126377c0418def0176433a06bc6590726022e1cd8dee807b15a42538d8d077642d42f681811fb217dc09284e1007a33d4670808b0cb20e4c066c39b1a21022e288853b1eaa18a40498cff0106458405d8d10807b15a42538fd91b1a01847a383bb0bda049485a84e10bae1444045853b1eaa18a404980cd040e00f2066ce3f0e9a409c7f9876903e2385417191611c5202ee169839481273f3c31e82650659022e2b483bb0bda42d42eb85110cb200f471f874f204e1ee43b481f11c7238d438e83a907ea0ff43288e44807b0e4c6d8839b1b2d00be010851106ee0dcc1b782af05c21c1c376803d0c363634253813d1dd202fc01280f90202040c0458d8f01763d1c86a85f701ae37f46388ceb1baa00bc41187470e4a11ac04940bb80b6129c30d85f10bf2380c2df82dd1b7a1d941ca8cfd019a03ac6758def1bd231c416c81df005e1c6c6fe8c7f08c64384704408b86ee0abc1b9802105c20d0401e8d8d1dd2022c16e87070dda186c09e810101ae17c42df876506de0e540a98025017e36f40758cfd010e041425385d70d5a02ec07f875318fe118c01a80dd080e000c6328ef51e423b246968cb71e560b6401790e081bb0dbc1c183ff271902ee0668511087a054c04380bb1a4e338462b8d2d1a123444642805b08663d7205dc0dd01761cec0c38467103a1cb43e984b7097610cc3468f2a830f3bb416c8ec481ff3af46548f1d1e2e016424540dd82a603fc24280dc82a7076c0ec8db081bb370c6578f2303b2124406e40ff810e03746578c69190632dc233805b0d561c3a06ec08700b200bc822871b204e38fc6e140d79e9a0fda045cd8d0c3604f408080f9094e14442f985f91e8e43542fb808b0a763d5494786012226118c93a82d301ae365c71c8c7519ea016c0ec871d1b49035e04381ad03a2338468f8d2f18ae124406b81528117363430d813d020207149e1403d8e0e1bb41a082e100420ddc1b9836f055e050417c85bf034603fc031853d007a350c6ba808700be022c2fc8c511a9e213416382cf059a17dc0e88d791aba354c6b28d71091a0ea416a8209008203740c390728117)) (q (ReplayFast.packedGroup 6 0xdfc1be8c6d1b1231f46f3416b877a0f142408b0c82a7136c1b982af02a6427c2ae83bd078a12045878237050d054e26d87d50fae14a43f4880107320dfc1be87790bce31b463e8d8882a3271c4e084db03fa274410080f301ca26f426d8151213e48e4428852882a30ef41e28481137d04160758b7e8127024c31240d1811a11fa01dcb27070200ec01c40cf86e62b241b9802115a200bc1bb897515a6022c0c58041159a0abc0678ad506ee0dcc4ba81ed0abe26e49158ad71f9220a4418875d0fae1fac4028785213e1de494e808d077a10f406840cf83da062c2af84db03fa2b742ae852906f60fb2020c373022a13d4020836f06e60ddc010802f022a033c08281a31afa07fc89b815100ba19d4482415189c2068428683cf2546054405d8df482a34a8c01586111be9041608a836f00420ddc1b9802f019e35f448280fd8d0223ea067cd7d03fe44dc270850d1d860f6c06784f50081033e9518df512d603360d180ba812702ec4b540918eb206549c6408b822a022c6be836f06e623da045c08b06de0dcc1bb8021005e2b9c4bb8ae515c607b426d8091077a13e43ee87d71062200444a88530b2e2bc456f8dfb1f922baa048c37306de02445748737137502461b7837306ee2b8c0108ae509b625dc0178ae701162b7c2ae86550fba1f5c41888011f92378444a8aeb23ba2bc2045c36f06e600bc08a854f06c62b8c2af8ae68107167401c404191ea35f4566403b963a167458d402f86e600ec1b78377004200bc56390b515ba0e04020859715a200e44ba40418a9e17cc0f28041022a36345668561159101061c08ad112ea062c7e386cf0eb63ce43f487950de60d6441c865f0d7a0a2425f8581087a19b201dc36f007649e488880410a861ab4020403b80760104017854f06ee056414b85bf00c614c201dc6e5007603349e1403b804200bc1b983770106022c01d80cf1171020e020802f0a9e0ddc1b9836f0106024426192950786024a048c041005e153c2f885f90b7e07e46e0408380821b94017854f06ee0dbc04880fd010617041e180ff81c60d1a07ec0410dca00bc2a783770a9615242e083c301f902461b7837306ee00bc2a78092811700bc2a7836f0122152c2e086e50a9202b4045839481fb0dbc05680e3872a0bb435940918082024435640cd805e153c0358f53094d02461b78377005e153c37280830b2e0dcc2f68f55094e07246538317012600ec2e2825518b5020e2f8854709d60722035c49b1fa5010e18386b2808300bc2a780cd0082129c1dd8659075616fc20380cd00821964017854f094e0eac6c681250dca3a4c30d84e10a6a00aa020d0b506de0334017854f00d6010408a837306ee0564372817d012205fc04186c90d8e4cf42a485bf0786032c021801d07660eac334847900fe10ec07182ff05a208dc89440dd84de354417582d080830dbc066802f0a9e0ddc1b980410125035e33986771629024e0498327010501061b780cd005e153c06b85c10b7e05640fc804102fe037404181590dca1b242a486c702fe0ddc1b7806b0042068c0658043003a0ecc334807f087609846a28d5f1a6e447c6ab40dd819a07e41b7802f0a9e170403585bf02b2032c041808b0d8e010c1d584010c42000a06bc36f019a0564017854f267a020a066c02f0a9e0ddc1b980cd0b5a0a5a067c18b1201033601d837306ee0084017854f019a165c14b40cd870222d401c8900818b009c00e814481771b1c362815b0225022e372808a81470ddc82d403b805e153c1bb837306de23dc0ac803b0146005c00f80612665028e017854f06de0dcc47b809106ee00ec0ac86e501061b243638327267a15242e085bf0196024c1e1804102fe010c00e83b3075601fc334847905fe10ec05182d1046e14c45f6409382b205f49a98045028902460fc85f901de4d4a041c12d24ba0bcc85a83948077056437284e10c36363485a84a71d26049401d90dd0e2d00ee94d8df5027a00ec951405b9fd63a8a01dc3ab0cb100e60c582fc805f0dbc01785690076024401c805b00d70564372806500ce03142a483950d92317a02dc02f0ad200ec2f885f9012216fc0fc803900b601040ac86e502fe01ac041808b8a92022605682f303dd020e0ac836f00420ddc0d18043003a0ecc1d58401076e19a423c807f0876028c13082ff05a208dc35980031d12381c6e3911f1d55010e0ac836f00b205740218feb04d60d1c840825280d707e4065405b82b21b940fc85690c36129c74986590756032c02cd2a3017501061b7911106ee0dcc0209081072a1aa4179925d064e4f5c6b182d0808305641bb8373261e4a4494d862d27ae358c24482d0807300841bb837306de2b4401c8ac7031625d201ec06b131900e6017856906de03340108377034637bc01c82c90e1100e6017856906de03340108377034637bc01c8de305821c2201cc02f0ad20dbc0108377034603346f7803919d60b343844039805e15a41b780cd00420ddc0d18def05be0a246ed837313720abc046803905a20c1c02c8ada80770dbc0108377005e068c1b9803b008200f202cc67b0ce63aea020c56900b20f0c020911d07e637bc56e8381158d01662b48ced1baa4204045404182b20f0c64a854b2636126c893403d80760dbc0108377005e068c2b485d70a2237a401e81591b1e0e641cf8def1baa) (q (ReplayFast.packedGroup 6 0x30c9a5824b0c760be41d592a3057e101217ec41327890be602382e085c73c24789840f1e410b863108e7885bf0cf40ac828d2161092e106804704ee065403f80c104964d2a16ccec5073e390216ac6cb05a7161425092cc85931b942a48ea30d920afa160cf350a190afe91d939e8567068c089428f86360d2a146c6cb051313c4277802a806f00dc883426d87724bda12bc6f90ba909562aa855f1425092e10690fb21ae0dcc12542538202057a10bc1071ac507f62818f7083e3358c9ea862481ef01e40fc80f683d3132c359411b82361bf20f3c3f119cd078e12e827c83c3184414e866a83bf3ccc33541dd9e7e093c1a441db8aaa24d20e8c6ad0d5e03d483e41c589e2044a0dcc367279906d65a585a9165506ce6098c38835f183c30886ba80b7016c7b741ab8ac2157c53d419580fe030413641218242073a0c3c4e90a8d061679186a51d89054e01b80d30566441a0a8c4c50d6a11f40738138829f1b0c3638640827311f444d8478823b154c7cc87bb086d046614e86112619045e36f85bd0df503e603c827c819f4e8436280b481270c9c86c4091853a184410f408b8c064e8a034c6d50b3a1bd2021c67b15b50106973917c80770b1c167862510ca19ba01cc4e10a6a007a017c6dd0756495c20340218e0a20a200fc4e11afa159c32c86bb0756141a00bc5971129005601c802f00420dcc1bb80150a220dbc157801703fe23dc47a89011206212c372818b03da44d43af875b0ec21f643f487950f4a010447e84e10076007c00c8053008a06942838dcf18d623e42a78427112100ee0d18d38803f02fc09e92a301f20404081834b1b0e0dec0a783a106b20d6c3a382d50d7a0c6482485810cc20a3a00bc02f06e60ddc01d8017003e01840318f6502f206042b3814480770dcc1b7803b13762b1c56f836f005e0dcc573803903da008457280150ac6010c5758fc9266a20a42cb87d70272362c571404386de00bc1b98ae70ac60084572922b04ca2ba4948865506f6010c8d58af0808719ec2ca8aee807700e4017802106e6005401d8ad1031601a48ef8acd0086362a034c03906e6008401d8ad1031600bc56980151afa04942b3813300d244d45648ad71b421d7a034c4e10a0e0dbc0108377034a0dcc4dc802f15a60abc31486e124ce48ac196821704362b2456a85630cea377c40b8de2807701a401c802f00420dcc00a91df00762cdc58d8af903da27140a98b3b1f9220a4418875d0fae20140dc91710bce4a7404683bd094a1204585403b805e0dcc8ef8039004200540c580431b162c7401d8af5112244d425284b10ebe2c9441581511f922c82021c3730faa1f7c3ee87950ec620c40d991350736271c57d8359030a4652020c55f1b1500e6017837306ee260401c856312f100e61b9837712be0ddc1b9897500420ddc1b9897f005e26041b78977008225e4021897d011600e441888050bc6165c09c88b481170ddc1b986550ca2260c915898480830dcc1bb897906ee0dcc45a8855008225f4034c4e11afa04cc32c81390ace128c28383ab04ae101a020c37706e600bc45a802112fe0dbc4bb80151b161f543ee879510623f244c2922b04ca151492e86550cea0c5c6f0805d0122262a00ac02f00420ddc1b9836f022a022c02080cf23be00544be8981116a25fc42a84db02b2068c4af8979008607940bc807700d226147e488290fae427c2ae83bd130608dc049406986e60ddc0178041019e477c00a895f116a056408a808b004225f44c0897f12f2010c0f2817900ee21543728265269d010e1bb837300863f2401c89850caa48ac4c1403986ee0dcc6f080391315010e26d837706e620a43eb909f0aba0ef439b898280730dcc1bb8fc90dd6261435c81870b2a262200ac041005e00841b98377011614441578043035607b40f481e707362c744e3887d166e21e408c811715f6061401c801510523f243758b450d7248ac1ac85450f320f1c91b401589b61e5c3eb87eb06b2427c3bc857d06320efc247811d002900e601c85ab1bc23f7441487970fd64bcc41c877906321984034418786e612c42f38673100201743cb809082a3365431586b3071e1eca021c02f00420dcc04581510316010a0a8c02f00420dcc0a88043966e271457c815316763f2441888050bce12942588043167d054e1b9922b167219ec1a78b3e82a301041b9815302a2270457a86550ca22c7c9158b2082a3054c017837302a2271c57d81858caa19445a1922b168905460c284db02a600bc1bb816b03fa165c2cf815106de0ddc01080cf0346056408a837302f2061c3728dcd25221bec1cc89d104f2372a0c3c0cf02b20dbc1bb80210346361c2888373030e0e5458282d305e619448678dc8830f033c37286f6830b0104017802106ee0dbc0c24153808200bc010837706de054c0c2c1ff034615d46ea416ba07245cc44a4153805e00841bb836f0346375c0a8c201019e0abc1b98377005e022c01080410dca05640a88f6506de068c061830500f203cc072815302d62c1c240847d075a11840c283e300aa0a1a0c2c23707b2180c13e929b04ba00aa0b5c6b50cfa2c920a9c04106e6054c0b5909f077a120415f8af3046e19dc058805c82d71f543ef87e90ec61de40da843d08d611f45794153822e136c017837301161444157815302d6427c8bb85290732) (ReplayFast.packedGroup 6 0x122452b89a308de124436f835d047208b43a2c41d05821bcc398c155056500c60b58741026a0b4c0d48b6f0e621b7c18d835d13e208e411682c10de605549b6834d006201fc0bc4741924a0dcc39dc68311c91cd62b9878885a70dd4169457d8de60cda169c9930d0615f20f7c6f90dee0b4c0f7472f8e5e0d72398c92515fa2dbc09a835d13e21cbe11c822d0e5b1074284472b826a0d72393c1a1005514c62e385308e3f428c20293c0806305b40b9835d06360d34397820d0e3e03cc240847d09fe0f5c0078e79022609940d1845300611c9606082008e43030c0fd471fa09608022e5c5cb01951c761c78d94802304dc008471b849e1bfa38bc28313a609fa387c28304fe01244e945878d8a4c8a031d2ff0b6e04bc2b581f50a1e17e42f9804f08ee161c03142df8c9627ca030c06105bd0b0603082c085930184164428d80c20a32144c06105110afe03082be835f01840d7401f80c2007a01cc0610071145e0308516810f0184043470b80c21cc235dc0610d7501660308058872f01841cb470980c247921aac06106a9096e030825a8417018410540b980c202e216dc06105b51c1e03090dc8e0b0184939420780c2081a380c061269d0966030825880df018403746f580c240a2379c06118dd1af6030910c8023018400846b980c235da355c06126991a9603092b68d4701844b5432b80c20caa34ec06126fd1a5e03093708d2b0184864468d80c24d0a343c06125a9177603085dc8cc70184978439d80c20e7231dc061254d18b603092748c33018495145e580c2497a2ebc0610f99171603090da8b6b018486f45b180c242e22d6c06119d116ae0308c7a871b01841c6459f80c21d92247c0611e81032e03080ca80570184015441d80c23cd20b5c16b083a123c341836f147d15f61ba837312dd0f2e1e5891c8af34d941a5455d86460e2c09645498d0619ec54145438b7a0b2a247c36d02d510760b583c186da2bf2068c43d01a10c5e2de9355127a16420b5c16b07e60f0424782990a8612241b984848533018422981eb062e124414c838d1f6610722a1c16b07822bf41b9849109eb13d453e448f82d60f041bb8375091e124622981eb0fe6087435f84908a7f1b7c1d4431780c2032406183168a7b1a0c9e4453b8dfa1bdc36086bf0dbe163c455866a8a631b7438f87348a5316f41d483bf0dfa1b0436f866b11564d52288c2930b2113c618d82f4897f04541ae449b80c213148cd4487841e19aa237c6c30d8e0c7c1fbc6f91f4a19aa0b5c16b175e0fdc3418a7487ef0fdc0b5c46f090e126c25f84f102d62efc3418a7882d71444341896f14f6062c0b585970b321bdc36e8a768a232f144c9818b02d6165c2cc872b177113d633c8bcc897f126c25f44f183561a0c2af8bc4897f12dc1ba84bb8d0628fa25bc37515f9126e243846f06e60ddc57c849b002a2eaa24dc01512f2062c57d816b0b322bda156c2ad09230bc437c448f89122bf2246c139091a0282072c4c523ce17e422480e50e1a04e4246c01d1ee9122634186751501049e3048126890f0f042c183f2890b19d402e446f972211bc3418a6888df0dcc56f44678cf62f3c3398bcc87e70fcc33d868315060dcc581446584ca19c21f9cbcf07e64dd21fac06127b61e0c8cd42d385e20874169937683df19b40f7866a87830f045d1868307ea29ca221c6af08761ab21e0c681078110fe03086ad0d5e31e433490330d7e1be21e0c3c10d0a29f4357830713e110ee03086df0eb240cc37b4437a13e3ec42bd43ff804a49221fed3c11eb61cf2169c6c105a61bda1fbc37315e90fd61b98af287e70dcc57e43c187822ea433d8ba2878319f43408bce815302a46d5804d0161004e229801326f616421afc35f25910efe35f83a887771b2c0e6c06103990ea62de86f6874f0184116925f0c1e0a321b4c2011d7d0c5e22b841c83df183c9a041cf8ab21352063c5bd0be502961e7850680db0da40d14067a22a057a032c6c90a19018e05281ce80c30194030806280cb4cb4031406180c2216c11d8373111a1a0c431406180ca0184141885a80c7019c032806310de21a40f7806d062e17940638548862f0184031884b030207944228065068e0dec03383a710ea156c18b9111110a47cc43f905f0ca23f246508db91fba06f441986970d2a16bc3d3902f07410c5e43a855b00c6019474086df069a0c5c1dd406d80c60194434834706f6222c43783a9222247cc191834d0dca031c2a7888510fe21d43288fc910963f740de88290ad61a3c2d487d710e601b443b92330fe621c21d4c54f10de019c032806300c207bc445884b077e21ec2f28659238a4cc4439859710ee465c43f8fc9266a20a40f287d7075205e21dfc84b1d02019403186df069a0c5c2a783a707772164436806300ca0d1c1bd888b00ce01849838283050a21fc82f8cf70ca23f2474e8dbb1cf620a488f9336877307b41b543a9822a362a1d3c06300ca07bc03393010f3a170488843998fe61b14165437f8aaa3e5a1bec35b19664ce478743678b4213521b1c73d087a3cc21adcffb0d3a32921acc3d5203906760ce8378868303ac0bb93d10a1d0cf6303820d0c450cb61af913086333d0c35643018d461aac76541b5966a06d459b42f98b5210fa125d27b195a28ba0cacea707c501fe0308047041a09dc03f81950182)))) (q (q (ReplayFast.packedGroup 6 0x1eea3e0c72504de0d1c1b783948f6f188c2eb86c50d7e1eda3dfcfd90f773d8435a410582fe04140be47b3869a0d2c19e92c28e6f0634003879f0ada189c31086bf0f661cdc91886a30ec20554130807f030205fc41e87b988ce12023d9c061000e188435f86c70d8a1ecc35187b782aa0e8a3dac5a111291ece0c680070c4e1e7c2b6808f0482011c02881830e4a1ec67d684b68f3f4c741ea83590c42181c35d405b8c0a016a0c6c007031a0f441ec86190f3e49743d5c2610f47119c35647a19eaa1ab23cfc007031a0f441ec861900c24b143c8c33d24b9063600386270c421b1c0c6925d0ee309842a8c275096f1ac4233c4c90982032a0c6c0070c421b1c3138213258a018600386e3036e3a9c3008055096e0634003808f036e3a9c233806100aa15442c58f9504b22322030c0550c021b8c25b80550c021b8c5f183df0ada0eac73e807f1ed601840bf4467831a001c0db8ea700aa1804371808f07aa0f442b68bab0c8218649918269051a173c23381ff126e22c4721476381860802233c007036e3a9c02a83d10dc618040c6864104d200ac30c83d50ada01fc947828d216205fa0c6c007036e3a9c02a860108ce0632374c015048912de98e864104d20bda0c6c18d263a1384352418d831a0f7a233c1b71d4e01541e886190c021b8c558929b001e1dc41a6406386e2018a0a5c7631275001e3cf80070ca2052c2338afd06e629f42c186e8800f001c3cf846702962d341b98ab50b0612da374c685174512de3428be48297052c2218466893b4c9c1e0c62b07731c247d980ca870b3e9c94d436b893a1ab2140c7090501052e3cf83850f3e0dac3d583c10f4619443cf84b70dd2052c3d186d10ca21e7c5dc85a117221ec44c9414b8296001c6a0414b8f3e052c1c2c7a30ca22f120a5c14b0f3e0dae3d1865117a1052e1dc879f0f2247640a5836d163d052e3d186510f3e12dc3d186d10f3e1e842d0836d1306151444a836b1002200c3ff83850fae1f8c79c814a8f431e8c328879f17710ee63cf879123b21e8c3288bd10f3e1e8c3c886d107722e5458f8bf306ea16843d0899487731e8c328879f096e0ee23d8c3810f410ee63d186510f3e1ec41c0899307722ee23d8c7a30ca21e7c5c847afa48604e23d5c7a30ca21e7c49247918f220f063d186510f3e0f023d4c94b0abe24c23c8c7a30f3e1e4432889248f231e8c328879f0f222bf43d2c7872612042a3d1c79f000e1e8c5cc836d16991e8e3cf800718861b3c619838112a61e8c3748b4d06ea265c0f688a102f6484a3d1c79f000e310c619895307021b3c6019363169a0dd44cb81ed010622841b58c290b2e37c460b42a386f60a8a2f1c39b0bc51e860f688a08f3f1954325800715fe0dcc3418a7e8f3300a400e8248836706cc6124797a1c612843b947958d8e4df43354791800e0b7a297c6110cd50b7e29782df0a5e27c23c7c21d0cd91e360be8181008a3d3a3c5c17927a214323b9c4e31e0d1a7e20e86ca8c7f19d44d9451da61e18fa26fc4e30d950bde20e86a482971a7c27d84d91f2e137c28d851d02963df417b476d82da0d323b5ca090ab2282a3b2c38f019517160ea84f287130e2406545ad803a16b218cc76b0b89074609d8764800f1dcc3b68467000e1b8c0e883188f071dec3bfc5090a0e0f3c35d477b89ca107435d83d70a1d1dde30686c50c161aec284457986461ccc2bc8fa2857311e415c847c8eeb2ee42aa8bae8633190c320860b06311db63b9800708ce1db40e8c37303a11db63b9800702161db23b9c007137a19544e44445888a4e223b6c8d70caa233a253c61b094d1dae9c88508800f001c102876d040a099418d876b1bf643c432144a787c2129a3b8c6c50a724c1a28bc5170a191dae13286e30ed5001e2338757000e1dc426186ac8ee3099437192408eaf09943718dfb029f1904321860b22b9001e13286e3000e1dac3b64007800e09940a7875706f61dc43b9858727621dd457d865516851dd6371933b00ba1d842d0855920c2210c40288950eea25e432a89828eeb19d457e91ed161e14d4008477395ea195458f4771960a19545a9476d91f219544824011825e00423adc4e30eb5001e23385950eda099437180070ed70c6c1b683491e4a420493e4007800e19543b5476d88ce16543ab82650eda1954003cafb160a001c57b414f84ca1b8c0a783488edb1d5c132876a8eaf099437187568ed72d4c5a180071659119e001846704951d4e86b874c897316a425c44678ea6119c329865512511d4e23382650dc61d848d487050ea51da608181a48ecf16a462d40078dc61d9c3638007069a0dec0a493948ecf1b8c3204765825200aa3b1c55512611d86193932e8ebf06640e2475ba41244e23a8c28904b1119e3ad86570ea2119a3adc24b00061b8c1328b5112ae1d5e18d87558e0a0d340aa87538e0e4c8a3a8c24b00061d3e371860926411d362ed92ca8e8f097411682828e0b08e40cb44eb89d61c123a0c41d014916e62b5825a8a932dbc29ecac906e61a0c52b449f8aca129a0c3c5b9030d126e09a8dae87e715249ba8bce85a7394424f873c82d73e8c1a8403180620db41b784bb078200c601883f302d61a0c51f8681159226f436f8af3060e1be41c786b309921aaa0d4c5c3093505ae57e803182d61d0409a82d3035200c41b986830a7a) (q (ReplayFast.packedGroup 6 0x65403080070b2a1b7c11987c704860c6c2eb80270f6e15420cac0bd000e01842ca87cd0aa102f60308595179100be10b8195000e00bc05e881f1021085e003849d032b001c01780bd1a82154205ec4e10c02085a017c007005e06543cd80bd0f6708ec40840bd8f360654003802f00c220442e987a10c4e208c2ba85c101791e6e003802f093b2064030862b097a127406587a1227608dc8e94195800e00bc300826525360652322c81b0fb100be0178159104a1542017c02f00c2209400386df0f361ecc003861f073a0c94322479b8c56188436286c70c0a181c02d84070f3500be0308825000e189c311802f02b61a8c029835d179100be31186070d8e1b14313802f1d461e6e3cd85c1258a15d2412c061000e18042ca929b24460ccc75345c78b8e37b2411c3d105f61ba6276878c8c8b015437442178a6a085c31041958c8a201c74f819500920a0a40fc23b06ba3d643d08505019d207620e85068b6f139c40344f98b6e2d02030c00709f22074030864d0cae249c2e98afe80c3001c03084f9103a207c3288b030ba624a240fcb570ba6256240ec4f92382001a40dc6730cfe2af240cc603104239dc3e988610d7a19a2408c8110c9a4882408cb030ca22d5a407c60104ca191494d8ea7100f218411e802a89f301843b584f91003001c30086e305d34c7417447fb883a145a27cc06109f21daa3fbc1730be113e600387fb047e13e432b867f134513e600386010c420ef437187fb0c4608cc18d8243051a018451189f71472284426d87f709f21f5479c839d14320db43b389e88ffb060c7ec85f88ff7018491147f9a44e233a3fbc6570ac228423fac6050c0e07423f6c6bf0d8e1b1412983a28fbf26d433c8a348fb3312433c8abe8ed71dac87989f68ed7195c3288a3284ab09543b547b78ec2123a387ca07136d085e98e821685d319041348621042f18041ed82f682d73a9c300862100aa47d2030c16b069e001c030821702d60ba41c4931d260610742a885178d762ec21c4c2e926060e220b5c16b0d590e2620e931d0f6d0ba600c83db0a2e06320b5c007042e018404784c50996130c38787a10fda05ac30f82e92796032a174c00700c2023c10b84cb09861c3c26287a1263a4c4c430841d00560ba45d887d885d3130c17484cb02061f7c903837885d30a9c17486ae82d7218498e93130056186420e862310421afc1bc838902d62ec480787f527d60a023fac38906a20984065416b8202040c0b547ed90c24c74989802b0c32130c265862105821afc080834b0fbf0e241bc47b78c021a92387c061098a001c38787df13d61a144d14517a63a188436286bf0a2d1c3e26184cb0c021edc06542178d5a018410b870f0d5d1f6680789ef01951c3e2618708842f1ab4357806109860e3400387d925b2001c3ec80610e1e085c3efc65113621a1450047d98b060182387c1b71d4e01543878027075e09647ed470f8c02160c38747d38c064a6a3e8c3470f9f354433547cd8c46065c3dd47c982b60e8a3e3d21104dd1f166ec826e8f872c243428a448f8326fc3dfc67713991eee19681550d451ede371826b0c810d660aa834d00fe0536947817e80c3001c0a6835900c21e86430831b04763d6431183370c0a07445fe478d8dca393239bc3ab0c41174e18d868c80c301840a68359000e174c579873727461a1451f47378c0619dc02e470f8c4243e431145d3800e194458886850cee2934045805c88e713fc3654359829a0d641b98c8086b301845e4433fa46a008a196c6c706b1085e4f5867713e90636313862307b61a8a0a6c061065a001c39b8861252e11dc0138409011e063410b81ff23ee05349b28101067e08ec2e9874908e5174e4f7846724590cfe0038861252e11dc01384090c4e1c3c2e98261067e119c9168279127105360038737031a01840a6823b0f190536003818d0e6e189c311870f261e09840a6818d00c21e36483865111f11cde0c680610aa1175e35186f30c41174e17d810106b91546467865111b10d6635f87b2865b085c0c68061000e0cb4430929706b2056c23bc02b0d460fbe1e8862086b34a5c430805b05921e84310432d800e0cb40ad82fb11920cce247860507390cb6372805b0c420f441ec86190f650bee31383d10bad085e0c68061000e023c2ba8573263a0f5427083590dca189c310805106661a8c0ad83a30dca01642a8834c831b001c047818d0f3e15b439b83d107b20fbc430802b02aa085c13bc17f02fa01e41004217865a11dc7b086b5000e1cdc1ec83d107de21840158155065a11dc13b83471ec205c403c808f0f3e1864346912d042e08dc0c6856d00c249fc5d584710982164c2e983891f4a06d47028f111e323a1c7638ea91e52366417d4477800e023c39b83d90f3e0f441f7818d0ada21840158155030211dc3c686b488ef0fbc4f78466865b001c39b83d907a20fbc430802b02aa1864346818d0f3e15b4030808f0c461afc98787610f6e01e413c832d040205f2196c8210f3e045435a837b175615b423b832d05a233e43dd8651147d1eee5578ac1152e227455047b7850e06043c6c30b04010fbe003873707a20f6430c8061031a49fc3cf856d011e1edc30f83ef02aa123c0f887bf0ada060c3928467102626f21f7c6190f6e04141f78123091d0fbe082879f07de4c0c3e081810f1a) (ReplayFast.packedGroup 6 0x10d4214842f192d061678f8eff1e6e06120d8c60909d506b6119860109d500066738c4f082a06c40008919035a34f2275ce5309d600aa48ccd49082a352a218c427086210ac2118cb28863326c2188f049133001444c491588f20f9c1be49098cea19cc51748d58ac6235247bcc831d8a106c75c48a58552087a213c8a511ee10942138cb691ef32bc2168f2091e3181c31245ef8bde0df2473c4310836346a472cf770afd22ee1e781d09173229c87581cd10d24b5a457d0eb114d22b646e867b11ad229e0e6866a914b3c2478184331931228e02983589137014c1f148998c7e26ba44bcf09196e3c7c2138cef1e410076013801d027d089e27e8c0a81b7036c113489390d21332448c0c904ad1e6e03d8f7905e9128e35e83ad04660f8a1bec79b06f9061677f8ece816f06147958ec90d4e3c82059c0b7182a30f42d480b2816f303c05b80b2880b128c202869b0b99061e372856902b2061a446c6a30c3237d2390d38908c23dd439091ee81d3405c1ea8ec3234e013416093b70142030c07484611f41222e8f3903d271111260e091010891221e36f84bd00dd2216013819e91070e2c08b4449898a11248f3487f9332062c615487d973e2e445cb916d17312136191869b0c311a9663387070d4917fe36985fe8f671ecc426887f10fa1a344ef487f8f662e1443f868314c521fe1b9887d8f662b6243dc83d0142131c2fc4877a02e02d409281330d451ece42688770f660dcc33c868d133d1ece43b83730f6521de33c867315b621dc51d406580ca0cda43cc55f0bcd12362b481c1098a1d0c8f381f9091a112243bc34f13710e361c686b29023180440848758cee29aa439c8730ac2156c58c487395ee155457a487197ee156c5d947d98cf229423bac7d91632156458e42e985d21dd2437c7090d6521b69db877b274117fe2ff82908ffb4c743fd43418ad6143c43683410ff921b62b5850902fe139c0b1468d8d1a08ec363862290d30fbc24782fa90cb138c95c90e290c719e433b88e690bf28b433d8a3490b718041c1485987a618ea011cf750045215652d8d8b14b921467d391b2909f30fc1f88bcc85d70fc46ad427385d609ca14dc41d0536399a426d041122a19e44714849909202d2425cb9314dd21263fa9016908b0fc4378405b8c02016a26ec6d709b91bc62ac86f0908315647ce41b98d8606e21d7c4c5090107f61d781fc907f00cc85745a781e6169a2d9c0270b650fbe30283ee9077139493647018dca1c02148c651052120e61078d728bbb1b142ee42db80360b6a41bc31b25891d2e3a58675106b46b445f41aba55206ac2b18a92905b1b3c5c7867b171120ae2a485610ab62dca412cee1191e105476a47978ee611740a38796829f0dcc0a742ff85fe09fa0dcc6c903724d5234fc6db0d3d053e9a3814e88071b2c874850317f9053e3d9831b0dc609943aa831b0dc609941a4814f06da0e548408402829f1b8c1328dfb0c8643c40a748238d92139c27285e5066d207e394868314a91a7e383869e8c17182c91e430189ca07420c2c30103091fe612f87f89037362c60648118db60a32400c4e5091d1fe614d821e83b7076c49f47d98abe155459541b3a34206ca138c27105091f3636887cc8f671ecc52f867514c51ece33c8683170911ce0ae824c842f2a6454a867918090186239821700c2001c3d9823b0c461b1c34689108f671ecc030c47306e601823e6c6d316f501863288061000e2e2c33c8a6088e711cc3288061000e2b5a3d9c00713a91e863d08a730cee2a023d0c6790d0a2e9a27ac48909e906e62de81b90df51e6e69f8eb71926109464f464d8ace1384052823f8d7635f2016c41d00590186030864d042e001c11f823b13a901863268061042e001c32b823f04762782326c47300c2001c32b8ada8ba7174c5ea86791505174e339867f150108fe753821680c3085c0038061245608fc4dc4593a57a26da030c217000e3a9c030823b13be19e44cf40618ba6085c2c980608baf0ee48e9459390c23a9c0db80070b263a9c0db80550c02001c370832b07de2b2c3428a3a8ba7085c2ca808f06f1164e3578fe30d5a434432142e98ab615845f9421785d2085c003837315a9154632a8ac888e7001c564446581824a82201c0c104c649f2174c0070a92195452f86791709085e00386550a9102f6201864280c3001c4dc402f841a09ba003c007005e018440f821710222004017406180c2001c36f802f017a1dac30082e8887712f436f856b00dd085e2218060832b187c239402f80c2001c0ca802f08ca110c3d98820805f065401780610dbe001c2a8821707521b7c18d823b066e174c1ba8f5900a604fc080834b071e0dcc3d085710c5a1bdc2fc870d0891085e0ca80070aa208ec18d83750ba601840178bb70ade1b7c19b8f5900a604fc0808443069a040c1b982ef06da0aac31186c5042e1e840cd859308761d2480790750186383221dc2870876175a2c9c5930f2621942eb827919f223c4328864d1505175e4098f891251154603082170886204224ec30500f20a1a10bc061032a001c36f9064832b02f43b5821700c20654003802f06761b7c27890fa842f02f410b876a86b34a3c09f4217800e065418d80610c0202f401786df0c4215b47dd8ea7001e0d643fc410d821a0d2a06bc0d700b9065691180bd817a))) (q (ReplayFast.packedGroup 6 0x207c00180851ad9034e15a83f307b90216770840f1daa209400480ef082201fc13d8d130f023bd473a8eb1010a034c0bb816f0bd20b5c7158db51dee03ec28c81d32121044e3d9804f00ca0cd46c680f106da0dcc1168239058249fc197823b06ea24dc20e850917620da40e684190e22058486a8113088211f220cc0030726058408981a3059617a4487841a86d319a44738471089a114c20c43659d9a321c20f8ed280bf3b3476b8e571a1a37ac7388e2500be3a92032c065063a1eca1a9c3db10b10c76410831d01e20dcc1b683dd06a60cdc4a5889a863b03c40278353066e04ec09a81b10e2e09cc799852e80cb1ecc03280f106e60db44a6800306a60cdc1db831c86a70dcc1b686c7063e239c97381df04fd0c761c981150e523b54770840f104a10440eb8ef480cb01943d942dd8d461892032c065026a04a409d80f104c70da438b40f181e21eca12fd2db06a6438a0d8c1350a0a3dfc21240f390461432078c04f06da0e4c1b986090706152407880f3045a08e4197873d03623ddc40f84a703ee11341f1840f098e190c13180ca832710ac2088c8881e70e0c1b6804f0c120dcc1ba80f3066e0c7c1908669093e0c7422684530e06097c03b84231e8e0b740fc819285bb4ac42fa425f8c120b7412f82b79e7e19aa12fc90f0c120e4c12f8365009209f49738f5f1261097e48786090cb618a41c984231ce21c4412f82b685bb18241de84230e220b72333cef508263b7216ec90f07261824335825f854a0b7449440f3870603c41b6804f0c120dcc1ba849f03ee226c0798123026200ac333825f12ae09f4388862d090103ce30482e501e6098c3d7c957050d03ce172894f01e5127e1c1892c856f0adc40b8e90870708ec41040f1809e16e4304836d06e60dd40788d8d104614341c1822d0e7a1af49b6844d08a611c420c8cf30cd5106616e892e870703c40278d8d06da18241b983370d8619a4093cf77024d03c61b6804f0b720dcc1ba8335070604ec078866704be129c2dc860901e6141439e87f3089a11c42ea85f081e7255c172827c81e318243358f3f054a4b940608942809f0dcc027823b01aa03c4027832f047208ec19a837306ea0db420c849f01e60ad41f9c3e30d7e07da079c3f3103e0edc1c9840f00124a2c6ee80f501e603bc0d18001123620b44cb899b0d16266224fc36d06e6013c11680f1083208e411d833506ea207c20e85090726000c49a8567093e114c16592ef0f5d127e2e7849f1ded10661978239047608b41b6839306e606c4304866908a6173c20c8bab0ada207c24f8ef28833173c7bb836d0476152411c822d066a0e4c1b982c108e2207c24f8eef1dbe106477b449f816619ec33f81b3093d03c6078804e926f0f849b68687129103c61b9823b094d013e02787b280eb120423f80ef0de9013e1ba8373126e03c419b831d00ea0db4363866908a61c0c410804e80eb1c4402480752515013e40f83930846013c49487251ebe0a1a494cce3131e246e33d868312e5108e2268057012e064e06592e7050d030e3889075201e0b9423e80c324860f3c281814703250b963889075090103c63d9842301e20db41b983b710420b921b4cf33114d0b960788115126e0db41c9837306ea152400187291236048c09881cd06d2106c14388250cd203d4172491b8aea248c77a442381e204d409d81290e2e3ccc45387b281e324dc1b6837306ea3a9c21189290f662eac2b68ea70a9204543948609123603c41b4c71100f24a2c0fb889a81e315b41b48ebf01e20a1a48dc39307f6246a494c36d07260dcc1ba81350ae647dc40f891b0ee6114c06a442386da3a9c2a48331022a24dc1c9837306ea0e0c39487b30dc23a9c15e86090d9613a43b48423125204c40d8866704be255c13e871100f2120437a847e92af480c18880f5090124a60ff892306b2012c49444238c121b845338126882f46dc2118ed1082e3b32211c41108463b6a4aac16302f1253e973827c926f24dc3d9438386620e0c09d81290e0d24de410892d86e6129a1dbc3e7125a0edc334407b80f63de492342b79d22395c15b8d0c884b41d42fc440f881e24dc76684251db5103e770840f1de1253611d80b09297183c0fbc1f70a2925263078668928f133c81f8079030525165fc93a8830301e40fc8180886732c42198cbb194524fe328865517050b8e1718e99127e3c1420b8efc85fb362c27d820317b50b8e17e82e292832504340868315090bf617e8f0308323bea49fc42308223c3a1b4c56d06d124f676086ea8837323c778841b1dc120b6716839f1d651ca6394893d127e19541e384fd0fba20c441686ea92832a543428bd6927f158449ecb7907022d82139c28704e60a0a207c40f1da924de20c84131da124d648b867b122524c667188b6925f17542fa48e99c5e1dca18ec31d0c7607dc474492d880e0f9c064878e925335bc45b4927a71a1824681873c92431a1c039491d804e19ba20acc8d082a3b7248dc5cf126e3bca48cc4590ee523be33f867b11dd23a636385150c75239e152866a8cdf11649dd451588a219ba275c4570a29129e253867f0cfa19ec54544a7894e2ae43428be8894f1a043418a8e893f2b1433d8aba886b1f344748d6709b22a4454e44318cfe1a0c4ab43ab8aca127c1d584a6885f4c74247442991ce349a213c431084e) (q (ReplayFast.packedGroup 6 0xd1c178c2f10cd510c6146825d253e087a216c5c1052d10ae0aa876100fe05fa214c1cd03a61b2c0148f7088470d3420fd0ed04f9074e0e6802b1c7619a20c5c6e304ca053c30486cb26ce04d4411401386da0d940c5841f045a08e400980d502ee10741ba831b026a0b0439881d2802703540c584e3083e08e4116801306ca0dd418d891d03a2108c22983090cd213dc212c6bf2651108e49b82c0883f107c06a442185ca1eba1d3c3a70055107e1b2818b06ba04a409d81cd094e0d7409a813b03ee107a009c36d0026035220fc1d10833097438b43a7879e38ec006401386ca062c2538013074e05dc18d8337047208b41ba8416874f062c09a817680271b7c1ba831b09c64ed400984531e0e1cd41d38336882f1b7c3a244158da61b4460b440f8dbe0734365936704ba10720c5c37503150cc622986690d8a1afc18484f7081d062e0bb836d06ca0c6c198818b0dc609948c8814f24ba18241ca8649019213c20c5c33106ca1c14003841701aa0f7420a85410dd6062c414441786620d9400387a50a821bac41487d701aa129c20b841388a61f2a198c36506361b7c19882650ea90f3630493b286630d94382800708320f740c588290661062e25387d70fd6104c0c5867f180e30ac43f83cc83172a545538971213e062c1de8779087a0032209c7eb0fae19ec341841315362aac1e6c779213e10f41de800c86d3002423c43319bee0344620867f1569034633d8683157d0236253846301aa196c41488310eba1f5c3f58805011a0da41988c07185621fc4cc909f0f0a1de41de80d0866319fc54a8aa712e2136c84f8d8b031607b444a8581007e179c2cd82d789620f32046c831100a20a43f587d70eba0b5c48d867b0d060cc42098a9b1556179c3c28779213e1294046843d077a11ea20cc3650dbe001c9da84170fba20c46fb86eb0da62a8433f8c1e882f129c06a83650832107c33f8c07082e306a20fc365152a105c54f44198cf61a0c54d8aa5082f13ec1d384be882b1c1418d810b0346097415f81cd0d8a048c86c4413923619ec341818b15550e9e229822d0cd21c1418d83a705120554207d30f26ee07aa0dcc1b9018e0ea419b86c103764d521f9cf3f27190f761ee867b0d0629c21eeca6d0cfe2e721b4cc370cfe2ab21b2c36506d10efe48b867b06d10e6635786ad25ca00a47a243938dba4ed40f740138b7a0efc2a1801323f90da652f867f170d0d9633d868314c90d561ee907503090cc648d81ed05ad0cbe5b28b808643153c49182639c5e4532101c20317bd077e0e684de81f7165c1cc406b8a0a104202fc3e70cd1013e2148c568093098c34687b3009e098c02f837506e6012407d871100ee01e416a836900d61b9c20c86af00ee0dcc1b6830303be0cdc364879485ab131424093cf0271077e198812302ea3dfc2f981cd05aa19a207dc04f00be0da4035836d06e6012440f8549072601c4209858307b901c667786ac80d70da41b68373009e098c024805f103e15241c9856901e60f7403580790f660edc20784c30d5e0c0c2d886f50cd901ae1ee85490826109c357806b09960c0c03840f38ad213141f991e680bf1ecc1b6837506e6013c024805f082a207c2a480f304c60e4c49383b703be08b411c832f01a6103c004847f08a200ac20c80fb0ada4a94392869483bf0cdc363831f064207dc334802b089a01dc38481df04f9017e131868d0f6601241b6854906d2098c1b281751efe0dcc1ba8711066a0d54098833101e6118c1c983b701a637743b4805f1272251434181aa80bf09e402f8b6b0ccd0d9619a836906ca2184139436586d20db41b98049066a0d54131813102460cc41c985490f660edc06980fb083e15b21aac7b31042207a079c37301e610548e680f3009e098c1b28419066e0c841b4807900ee0db41b984150092152440f83dd07260d541b2826302de01242b6836d06e60da41db839301e610542a4881f07ba1b24361854d1112103a1b2c37306da0e4c02480f3082a0f742a48365103e47341db841281e70124131836d07260dcc19a812302624c5c1ee854901e605d403c8365103e47341aac3b7082e133c0648499043a0d52079c0f306e601241b6839307ba152440f842101f60edc8e6442186da0dcc024881f0a920f74131813102460cc41c9856d239a107e0e68a670827104c41240f386da0dcc4939347239901260278263026a0124079837306ea4c9420dc6af06060c2c23381388093098c09a84151afa0dcc1ba836d083624ac9b688230b7214248e689270dce15f436389210cd2107c0248954883f1d8c691819f21c631fa20dc13501e510667b086ae87e716fc437426384c610541b983f31225105611d86230d8e0cda209c413190e10847664413885a104c64443cb923e0f2c4924411803a226a205c66b0f650fce34188e284c70cd40278263008a44ec807426386ea098c1778369066a09ca131c7b302760cd4094826306d30db41b98365924e1eca18ec04921aa47e480742d78d0619ec55941d38d7a0734334419383f617e20bbc43111de23ca089c239083903c69738310810b04ec40e404f810a013c1b9854904760c742e94085809e0dcc2a4823b0162174a027c04f0f650196035840a809f044c032832f047208ec19a80f1009e0db41b98375076e034c04240fb86ca064c20a40858726) (ReplayFast.packedGroup 6 0x17042b4929480f30614018404586da075c022801300e601e43b8821c80f3075c0b08045047208b40098079083a071409485090b0615ca03cc07903ae05840228073076e004c00383f904720c6c069857103ee0dd40ff8e45106a1cec171818509921e020fbc4c51f3e222a0ebc045045a08e40eb8073008a07ec0fb821d847208b418d86e5057e0d34307815b0bc907de0098045045a08e40fb81fb02c201cc003821d050a1ad4077927c843b09ec1fc8571112e0f2c78441d7866a0b041f0936d03ad07ee0098085008907de6d983e503af1af44a4416180e6011411c8013010a0584453866b0d7e1d820b0c013008a0db467b86ae810b09d43574045808a0214039836d06ba058409d8129083207120b0c045010a01cc1ba836d06ba01e400982ef02c21eac0eb81898d7e19aa022c07306ba0c6c0228189027604a40e68df4831301cc02286e5010a0c6c1ba836d06ba01e400982ef003a05840eb81890cda3d14356418989d606220ebc3750841062627482610d5a0e543b784f70a5a163c96887090b4e0c8449c4045810a01cc1b6835d00f20c6c022813b025207340c481f7043a075c01481fa83af4d9c36086690d0e141c0eb8282843b3cfc45341f786ba04a409d81cd06360dd41b684e3123a074412e821f03630a840d8418980e60d740228129027601e404281cd06360db400992f5031209740d8c3951d590626039835d008a04a409d81cd00264bd41b682a5114d0116042807306ea0db41ae807905de05840c48019008a0a0c130866b072a06c20c4c07306ba0c6c1ba8085027e04041b682ef02c201e4212866a810b01cc1ae831b06ea0db40098705026a048c0c48085039a071412e821f0542119c359920301a612020e2c1cd03ee00aa0c4c7050636042c12e81cd057d021603c836d002601cc18d835d06ea1c1409a8123010a15040e280290c2206240fdcf450cd106260038669268206220e2c36d00e60d741ba8705026a048c0b088a6831304540c4818b8fee17d20c4cbab0dd6250438982fc82c33cfc7d292e5083e0d1a042c1cd08621b04783845908ae00ac12e821f05420e541a390ed050101e6009844300e70db43d98013009201e43568239045a01cc0b08085083a062418f83350dba0fb428693771e8e19b20c4c39303de03e435f8949075a11543358fa50a0e111c37e408580261ecc039807902c201243568239045a02141ba90a3098a0c7c264800903fe17941f18549076e1e042ba86dd09da0e940d18001116d02160b0822d00920e4c0f780850d7e19ac6798cf71f4a03041ba83f903f624e20b0c3350092124429493b508de1ab411c83750a7611040b081c50b1219b4232821c80f301cc00980490f660db4237833706ea01e409d8129114e073479f86690312062c226870904e5062e79f827306064b94014818a84e71acc83a827c831304ec09481cd0cd2229c1b6891908ae0744150870901961c8c35940798f6601e41f6839303120e4490b841105c901e600e82ef0f6601e407c841105ca09ca07cc0f903de1acc35f92e50cd501e600e8529092214ec2b785c91c021c2435983550a9101ce00980490f660ec403c836d026a208c2378375066e08b411c86ad0a1a0fdc18f8f4700e50fde11c849126da11021d8c013009218ac12dc7090d5d01e612d882b00f1096e00987b306da0124356822d010a096c18f81ef01f21afc4a483990cd50c7e26284c1062219ac35f85cd0ded0c467d282e98b9a1bf212dc49104b611644a4425b8a521ab42f281230a7617244a340858d5a021412d81ef01f21afc4a4866b08aa111c7d286fc84b713142b640f983de3d143e540858a5215b203cc01300921ecc1b6808500f2006c012831f0c22229c19b86691e7e0a8408a80f90a9224fc3e686eb10521f5c12d8b7709f6206a12dc68310a9062e9a0811a81f3115c38480f9019501e61ba836d009201e419b81310246229c7d292e50dfa1acc1e18938810b0db4042801b004a0c7c45383371e7e05d4141408586da01e419b813102ea048c4538f3f242e0a9203cc6c30d8e0fda009c365063601e40c5836500f2004c2a7825b010a1384284833509c21424094813b063637d428381cd07621064309408580f202141168239083a004c2a783350a1106c60af930e810b096c1b2807906ba04ec20c83650026153c03c837504b60d741b6813b0252103c174808523ee1c5c0d88261050e0c4493b8296881f138c44093bb08321a1a174c0d50026096c1b280790a9e0ba411682390636103c20e81290a110ba612d836500f20c6c1ae813b0252103a12dc0790026153c12d407980260d9418d80790dc60994895814f0c121b2c174874d0a721922174c26506364974174867b01e1108618d834906ba0db4840842283b71a6c3098df281e321c42aa8561177901e603c80d481771b7c1c7906680f30db41ba81db06ca004c03c80f1063610841168239057e183c2a781a3039a0cc405d442186ca004c03c80f10a9e0d741ba801d066204fc2538053008a108413082828663041c3c641db86ca0dd419884a681e323ac33f81da80f303c419a807881e301e411683650e0a004c2a7842b039a17940fb84a680f30d94382835d0246073423d88e704ba0a0c13f807901e111ee13092e704fd110611682890cde1792215c155085605fc35f807f11ce))))) (q (q (q (ReplayFast.packedGroup 6 0x15b444b41c78ec617320c4c211038d004e1ba827500261b740c483ed05da1aba13ac37305e108e6532868516e101ce30180731ced004e1b98012837719fc33d89ae823718041a984de80271ecc11283730025044e00589dc80271ecc237801281d31fbc07440138016046c00987b30922036e4ee868113ad004e009811b01b6044c3d981b989220ad2089c00b0f66180c3f9811282c709d44da86851409004e00981350471046e08d80db028f002c143411b86ca046c00981470262048c0b187b3129610a4247885682c7046c96c87b2828f002c009811b01b62edc08a876b122e19fc21a411b802604d41df801301b604a409a800b0ae641744888893102623943d940db8026051c15080db06c9031e06381b90376082c9aa40db8f66004c19a8820802708e419b80db023609ec1b287b300160754009853b04fa011c0b181790e4a0f0c7d686b284f7002c0ea836504f60a1c2718847264a4eea13dc27b050a1eca13dc00b04f50b5688b870d0305046e178833704661ecc301866b27960a92089c9e101f319fc33e8a5881b70cdc11c800b01f207543cc836505aa044c06d83a88227131408980e5023615ac22242d5866e03e41b2800b0f320bf42de852905aa144217ec0f906ca0a8608987b281f30cdc11c82f10b06002c07c85bd041614a42c7858d110a0b5207cc7b300160d0412182330c0603e4964802710720a8437e80c125ea2dfc0b185ed02f10bc600589e10cfe267a174c0f5099d0b961e186ac856b180c964857f0542115c15a42d5a386117215ac0c1099e4bd2150ccf323920a92143c6af0d5a4b7c07a92e105d10a160f786bf0cd619a4454924b0df9044e2c18112850328645118f31145109f60ea88ae81b7067c06d427ba4d2211a13cce7700c109d633f867d1349004e005801303aa1e6413a823b063e006c45c423b8d6641bc67b848100aa229a009c2330c064b2411d8013062100b61198243005909d60f780f90d7e121a139cec30f3108ee07c831f0cd64bd467942398016232a116cfa50df1089e271873524160742112c3f30ce1079e45f895303ce24ea104c62d08f90806129834c82373dd423080c9023507ee035862482e7048c09881b90b7a05cc35185f50c4a11c428841f78d8e18ec1ec862483d315cc8fb8e4483c718440e941db8d7e075e17883948327097413088e683130e4437c41478b7a051c2c786c10751053e3cb8e3b0ee5052e36f903a823f13b44284113887e07bc1cc818881e317bc28740db8d824d5203ec66b0cda183c22d400b86e6002a009c4550cd1002e005934700163d64005868d002501160ac805902c100ce2a0807d177619cc07840138016044c11d804506ba014c019884906ea0db409f81010026188c18e930f13de0e52009c00b047601141ae81131092014c1ba813f020200cc1b68013261e3c9408f91e28027002c11d804506ba044c424805306360dd409f810700260ef408a80070d964afc36683f900fb1bac41487d7044d00ce0058f59001608ec022835d000e004c089836d06361b7c0ee803302460f4402986a3261a00aa019c3d104760d7402986df10920dd4451813f0e2e036c11d884908c618542b883f91cd63aac104803304f21d2476482251a5900ce11d8e6b0c2a0a1c65b807d00663912089c00b1eb2002c11d804506ba044c09a8053262d044e005823b008a0d741ba9287001608ec022835d00a604a4073c6a30c45036e362878d018742d42ba4033907e00cc06d409787a60742039c353243101ae8749050809320843d940458f66004e1c1800b8026002c0a785950e9e0122005c36d008a01cc00981f70186002c0bd83750dca0c6c04b813b025201ac83a81130e8e00aa035c097025204ec03583750dca0c6c07381138052064a073c6e5063600ac12e80e30691025e41d811280d70dd4372831b097a18ac29883852306032c384846708fa11e43888097079e00ac2f281e28017004c039804503ee030c0738375098a0c6c246800b029601ac00e82ef03b61c82073c375018607dc022807301ce15d4005c6e50636075c1ae8113029608e471e90e90015075e00e82ef0822076c19891a7009604fa0a5c6e50636044c71e82b882270d741c285e481cf030c039810b04c20584039831b008a07dc061810b04ba076c38286e5002618ac8c182b504c2119c23c40c383ee030c2c180128187004c0fb807301ce01140a5857302260dd418d872f027604a406181d704ba4b2c35f822d242e22920ebc13b0e820742089c37506361b7c0eb825d03260d740898508832704ec09483a6829701cc07381f7002604d41ae883b06ea17940aa86ad099208040bc827b0d5d039e00981f7008a01cc073854f175607040a581f503f21c1405082d481cf004c0fb80e70ae207ec26281e906ea064a10bc3750a7e0392073c01303ee01cc1ba870503f6039c16a81e9861607a2073c0a101ce07a20fdc04500e6001c2b684f5042e07ec414882f104e1f5c4058f39043a09cc2a082750cf221f45568abb06ae2a7a13acc47183230d41ab8b9a84e7011427a821d00e60c6c36f81dd044609cc33c8a9f156a17fc1f8865f1d3509ce18d86df0446001c60c884f1e25087633a868322d22a8a0fdc6eb1bee1b4c60e8675182d07de02291cc829724cc33a814a83af1b7c2068fa70e9905861ca878681a7) (ReplayFast.packedGroup 6 0x7604083350026020403386df063601cc06180a1003a0bbc309852706990286039806700260c6c061811f00163c04187808109c242d405081ff20ba22c463b8e1d1c2e388c70880d91af5030e04080670186019c00980f186361fd46fa4073810205dc03380130dbe01cc080408186e6020400980670dbe0c6c00580f1097a18ac1858cf3020e4ed40d180cd0f32053c0df818923060d3429b81df17ea1a0c3d441df83fe1d2c71c8dd51c86386c330901a837f004c033800b03aa12f41c984670475053e2168066820f019c04080c2819b019c9da830b00ce033400940f182ee0c2c00980f100cd033619980cd073903c636f831b069a056c199408186e6019c2708013063637d4005830b0426020412480e9834249aa040c06709c2004c18d8df50c3e1432033c36d00ce0cd40098081097a019c00580e905de041c2ca826e81d3019c009831b01e216b4074826903a103c603380130dbe12f400580e904de00a47e785010a0623c407840e980260c6c36f806702524b2a040c067066a0dcc00986df00ce0204074814f037e0c6c06a801d0c120fec8bc41078026041c033414f86e6053c0748f3f03cd06fe300815f914618920a7c01301d2019c18d811784a644aa083c6df06360802080c603114602c2074c01300ce020417786df0636002c07492c304a60d2a074c0670016004c36f831b01d2041c08083a281d3004c36f831b259502061b9808081431b7c18d800b0436354496786ff211a0d42040c0670276004c36f831b00160204050814f02be077c362875300261b7c18d8067029e16b4074815f044e07a40df808103be1b1408b41e98026019c040814f02be077c362866b1e7e0c6c36f874c83bf004c18d8507241622ea0afc14f0142057c27183fd01a906fe154824f11221c6a0afc14f0142004c36f831b0d96182406a414f814203a40ff800b1e0222c40f440f1a0ba0722050c0130102019c094831b01e202842d6848f00ce04a4009831b010203c40508ab10a063a7a078d3a11002033a050c067027604a400986df063602840ef814e8143019c09480130dbe0c6c05086cb09ca123c033801306361b7c05086cb03fa1892050c0130142019a074c0810016004c033813b02521b7c18d853f052e170c82e80e901e20bd4018818503fa16d208bc49703a103c60338013063603a429f8ab103fa180419a862481d3002c033808120ba004c094815f0a7e03c407481fd09ca0722078c06700261b7c18d812902be14fc00580e90d8a07f43ac86271fc21d32074c0130dbe0c6c00583a2815f002c8a440a180161fb2040c0130636019c280813b02520204905869e8103019c00581290026057c28086df06360e8a033c36d06e60cc407880af0d8a0c0c00980670cd6085c0df8dfb080a4e1a033c0af0d8a0c0c33580d5015e0c2c105808100ce0c0c05786c5066219ac07480130616090c49181ff01e2045c08888ed04123144050800923d2001c5f84209918219cc4614117860602bc3628331010219ac07480130616090c36f831b09e601ac136836908fe0cc2040c177015e1b14311820b015e1b1419886230486019c0408bb7002603c418186df10d2044408b80a123d21bda08bc00b00260c3c00381528103004c033800b061e0cc407880af06061b7c18d84e309ce143c0d283d51cb247dc16f82230062054c299881280cf02bc078833100260a5c2e183030d8a019c335871d1e9618b4104859f0bf1019e009853f015e002c0408067022d020600986df01e20cc414b85c30636491c057853f0016143c03383d70062020440985f71e8e1d641c7820886630dcc0df8595060606fc0f3d38d151906fe05786c500261b7c18d800b097a06fc18541539d92360c7558e0702a634b20dfc02f0e99052e1718030822f0c2c3cc85c480cf004c36f86c500ce0cc431140f18ae60dcc078830b015e045c0a5857100160cec009871d0dbe0c6c27f81bf05ea00c4316837c82970c2c005811703aa1e640578013029614fc279414b86164784009800b022e07540cf86df015e1b14078833b06060c6c27f866b037e0bd40188dfb0bd600044608675117d045e057830b0ae2139c21740f18ae60dcc1a0830b00261b7c18d800b03aa03c408b8fe1259503c6078830b0682002c0ea8799002602bc0a584f281e3004c1858341001607540cf87990dbe02bc18d91e10a7e13cc27f8223037e00c4078800103ce1a0c4594341815e0c2c00986df0d8a019c198c2330d8a0c6c005874d011209ba0a5c6df09fe00c438c89150bd218b41c786fa815f0dcc00980af06620d0418d920b0616002c124805502950d0619880af00261b7c005830b04220dcc3cc8249008e01540e4414b8636482c0058249008e075420683410d26052a1a0c31b0dbe14ac03c430da3d20c3435543318ae202bc00986df0a1a0d74005821100aa39ca188c9af0cf626d2057c01306361b7c36580af1562002c185861f0622088c0c288ce864307fc45880611c890c7696186f88623002c0df40af80260c6c36f86cb0616187c057430b86ba004a181c37306da004c36f831b1e7e0bc4362874c85fb37ec2c2873c85e31b7c9bb875885db0af40c241c9806206140e484270061004e1b68012856b048c098802a854311d43364287a6c219b213dc031081215b413d8285a0620b8a13dc0311756)) (q (ReplayFast.packedGroup 6 0x401780090016012c0ea86df063612f403386af066a011c7d6818280eb004c01780090016012c36f853f090615b2037c06f0d0618fa037c9af0cf228b2025c0130dbe0c6c017846d248e002425e804b00f237fc037807480f3004c00e86df063600bc1ae804b08da491c004834d02ce01e2033c1e30a7619a42c286ca8097004c36f801d005e0d741d4932a805f007400080090096051c009888700261b7c18d93db248e002c25e802f069a1e640ea856b02de13cc0189175042206241be831f03dd012e0098001097a0c6c00e86df00160d74066834d02d2012c033407980f201be00986df06360074004835d026a0af2025c88700250026009801d097a1b7c0058009005e1d84025801306361b7c12182330185012e025801300021b7c00584bd00cf0c3437b404b80120cd400980010dbe007425e806f0026007418d86df00024f6c00584bd001200bc3b0819f048608cc0e9876d009616f48f783168097007400986df0636002c25e8009005e02043b0804b00cd023636985de80cf1b7c3b080668103004c00e843b000100260008013003a12f4005800901020cf4137408180260d740918135032e1b7c18d808103720774351821f0519020600986df06360202004c01d00260d7409a84bd0016002413780cd02e64722004c013003a0c6c1ae80010dbe0d340b4888680030dcc00e80010012004c0858159216a09a418d800b011a036403f8249026201540ae81790ec64614063803081b3004c18d8001003a002408582690c16034615a835c818f0df4292863c811b004c18d800100122ac42ee8ea680130dcc0048013003a1b7c00580c700fe03a486b8131011a03640bf40c781e2031c000408d8002004c36f801d0012023406880e681e3004c18d80010d322ac2074c01300020024046831b04162ac2068c00b026a120c08d8846811b0dcc04640a19212217a046c009066a0024046807f0026007436f87590dee1a4c0bf81790bd6071a046c08d066a0022046c0130636000400e86df0ec2023400480a1018f19c406a40a18c02012c310408d8026007418d800900021b7c3b086410d8a1834379850c80130004009801d06ba065c0918009011a09a43a8408d802600741b9835d0246065c36f831b0692023418d870704b2087c144408d849e0bf4178407580f203bc0a54009803a0004009835d026a0c6c0cb812306e6002436f842901a9002636f8ab10c0207ec17e81dd092e2042000c013003a002c000817b021620dc97d8d5104320d741b9829f061e0cf485a800900ea0234388883d26a5023600281aa80eb0c3c7358ec91d560ac418840098002004c36f800b063600740ac83a309d205ec41b92fb216a042c1b98219053e0d7419e830f003635442a7817514ce00c415e837d001200141ee808d1bee034455a40018026002c00080a1018e0004009831b003a1b7c1ae813506e6033407480f10d3601ec15e81c90e2201d2078c373018e129a074c013003a0004066835d026a039e29f856c819b0d7409a86df019a036634986f8819b0c6c005828f07460ffc96140c78002004c18d801d0dbe002c0638fe1005e090c14780c902aa1bfc24786a304ae13bc36540c7802600741ae81970246039a03dc2670569000600e800100f6004c36f831b069a04d40b381690dee434c176803080f7004c36f831b003a0d34000816502d204c409a876100160dcc187807b018e0334119825503a60184764839f1c89033600e80010262004c36f876101cd01ee009801d06e61b7c18d834d0002059c0b48131026a1d840668233009601ec73b81850ba50336009801d0dbe0c6c0008131026a1d84040c6a303f50006009800b06ba0dcc00080811e021e64066853f01b2015413d40d987c609ea066c00b003a004c1b9835d01021e64780800106361b7c1a4838f19e61d8427980af0312011c02a828704f600c41be862d094d0206009801d06360d7436f87610466090c04080c38d460a32040c01306361b7c00e876106ba0004025806786ba090c119800b0d460b82025c61f00d50006009837306ba1b7c18d800b0002137c241861f108d0006009801d0636002c1ae86df0ec2067c0258f0100ce011c02680550a1e1db42b5822300620d6c000896312ce21044b2406780960dcc06a801306ba012c005837304f9012e0058013003a0d741b982730dbe1eda00ec36d003a16541b9801300ce0074025808101863cfc9c680d481871b7c18d860110b60d6445182430c4902061b98067276a030c185804b0016033486b804d03aa3cfc04081a500160c3c12589230aea054a061d0b500cd020600e806706160dcc040404b803a165400588ad00ce007402580130636090c0d6408180261b7c18d800b10b61384057813b01d1012e1b9801d0b2a0c2c06180670026007418d912b02b604fc02582ef0016020406c82ab061e092c44c40d98c124a12061c01300ce007418d8df50c1a182c0e8830a8103019c009831b003a216c30086df02be0c2a00ec0130016007404080a19fc21d62040c0130102007436f800b06160bbc18e40818016007403380130dbe0c6c6fa8219063901ce43188da803b004c033801d0c5612f406586af01ea1ab200ec37301020cd4005801d00e6019c85a80a10642235401840a180e60284033801d216a002c49183208143004c04080f100cd) (q (ReplayFast.packedGroup 6 0x138c2e485d08087087454c403d807a195429e403d8c2a00f40f4800100862b4c0df80d3035200f40f480430c2a07dc1b7800115a61ecc0e88acf0da61bac418880503fa138c14c82cb15b615242cb8fd083fb2b3c568935103da25d20d4c03d03d2000456681f7007a07a40008615002a15240d68ace8087010c1b781f6808700f40f4800101a607dc0d4804283ef00f40f4800103c507a64f1800b15b900f601e81c780161a0c1b9899e807b185401e81e915a62b442ce81c70d9e07be26a839b037907a6069867b0b062b6a0f3c56b0bf1071e2b18548807b00f40e3836d1371071e005803d06de078a01ec03d038e002c33d89e0838f010c01ec1e7007a0dcc4dc403d8f66034c229873d00162b5c2fe81e7038e2b4c157861503d22b343d984530e7a2b5c0e386ed002a1fc42a48acf012e165c0a9803d037907a62af8de1106220cc40287a712ea2254563886b10ce07b42d283810bce3f7424583a083cf0de40058683133d078e3418a3a81f703ec0de403d807a0cbc37781ed266906a60d484c50dfa337c35941d9898a45bc9c641c7898a114c23e82cd0d6106e65218049148d039e51f8a43078e039a0d8c67b0d0629420a8d3451b6d044e229815081a71a040e4800b13ad01261e38048808f03e402380d30226002c4ff411381f2011c58780d381a606c4089800703c6011c07c81b9165a2d4c5a185450da61b7c2ac81d883731b3c5968b430a8a071a0d8c685008e03e40d8836f149506c63428113008e03e40d881b91496073c5a941b183c6044c003804701f224145968ae907022bf42ad8de1037a20a42d487d7167248cc0d88b1e822703e4023811315a9078e069804701f21a1400a8a4a83bf097492e41d1802a0de2023c04701a70dcc00580f90025011e0e8868101a6011c003809703a61b7c4bd8b0d161207b436981d98c6613520e9c09712f62c5c5868b0903da1b3c1b341d1802a06aa069c68111f6074402380f901a610ec0dc40d38d0223ec0e8856b01a6011c00380f9162e2bcc58486cf0ab61bac0e9882704c62b8479c8767161507460698681008e001c5838af3035a2c22069c68111f6011c07c81d90d02034c0e88b0681a71a0402388fb0ad205640c389bf000e077c2e084690c563cf406941df960e2c5c5858af309523782010c0211bc1077636f86f70eb2170c3b2418f8f0e063c179810a83b30eac32c41d78dbe09941e641cf8dbe073a0e9c36f035507462b08af2839f12f41fa86f6808f073c02389b8839f002c0e4c6811595071e2d081ce837f158c01841b9829e06920d8c56b11d236ba0d6c3c7028d06ae3418681148106965a8867d161d065e07784d0831f00040c741698c1a05a20c5c0270dd1060e7db84f882f7002c41b417780164bea0b9c60f0a29029627280a4815f02bc89c403b8c0600ea0b4c3290ff1058636e85c682bf07646f241538da60a420a7c6810451052e2b191ec8027012c00941478ac23e1209ec6bf0ec21a8a09dc38f04c24a42094c3d307b618642d986a309bd041e08391d2823f0e2c3ac411b9102211c35d8572817f350405f40f98066208406b8033104203e4083c34f0f8104063e781d7252103e641080f881ff1b4c3688b2e81f300cc8e940f182b215a40bf40e9938215544e140099382270c00489d081cf290c7cb8a4481b70f6c1e9888c817f363430d84e10aca02fc3c6813c81b30cb4311405b82b215a402d40d181f208e2061c0c314a21a1458a40cd93da156c50440c38cfa19fc5204097a4de158c9074081a10e341a03dc6e1065501e64d3868513f101d69e880eb02f901ce33f8a3e80670dcc1ba8ea70065019e1348497008b1aa4710403380ce00cc31280450c0e18140684045806602c400588c70cf2236a019c36d006620841de8067000201cc00e807901020d740cb80970a9e030c1e88045175613140e0807502ca01ec07f4045832e0112063c0590729030e00e806700e60ef4410807906ba025c3d0856117b1025e08a800b1bc220a43eb84fd134e19e45074081803a01cc03388210066020404b854f07f2248c3a18448812f002c03c8de110521f5c1ec83d1077a0c6c04b80c31be6386435184070b0615d485340c39bc220a43eb88d3213e288433c89aa812f231c33c8a0f1f2e285a040d28706b901e600580010b2500ce1b6807300160b6c41083bd00ce000400e8a8d07a201e41ae8837022a00ca03cc07300f2188c3628067003a02042a783f90f1a0bea040c00b1bc2209c79c87df0c8a4a3433989e680f300040058a370ce628e203ac0010a9e01d40b08baa80eb062c0e0887b03f202e423e407380e64c5409d812905b901ce1b6807300ce1b8c30088490636100c1ae407380ce1cac4248075001601ca03ac0670e56002c18d800106ba04a404b92c91aa206c2037c0010016237a033c36d008e1ecc05883bd129607dc4248001001600744f189d913aa0cdc3678561022a24f2024c561213d011e024804680971a0434189a4808f002c06d402f90962e4c43a401d90420182009c9af0d0a27fa004d16706fd00061ba836d0002165400e8013001200043158159021605ec25e831b0dbe002c41b8d511bfe0e8c10c84e90cd6460c19e802f09920ae2017c00b00260074004810b106e0dcc6a882190cd60cf48e64009800216541b98009001601bc03a8013003a) (ReplayFast.packedGroup 6 0x27a021c0110086001c004887301fe1bac41487d710e61a0c073404390e6002400386e304ca1d5c99d916b10521f5c021848880e32c9433f8a428023002430a80dd048e082c00881650ad601c20b2c0dd13861b4c00389bd0ab61bac008804b001218544e3816513960fc437881a71062201427186750d06005a0b2c0dd138e270c36980070dd620a43f580090022012c0b286750d0627341b18a4682cb08048d2837881bb082c008804b001203742b5843b098a1e0c0e091e703f204e425080b90baa36bc1bc81652429037606e8009000e1a0c51f821d148e2934524884514890876341867501ba03fc00380970dd620c4402801100960024271801780ba29244b68017059508062718201043a46ec29a86ba843b138c10081a106461a92008c0090022086a093c1270e79086e341899c8023012c00480070022018c04b80ff0dd620a4404812f04361a0c5228a3f149229342fe83f10c3a1bc41de8847148d086e031809701fe1bac4188805104e1f84417880b0f7a20a410d86830c2e291451f8a49149a3cb41f88153096618dc76c84388437018c04b812f077a060c42384d70d8212ec3f5821d043618bc34185991489086e595821b168908765948b3b04373f042cb86f70369004637182650b0e4c8c3b0860d002108664e782178cfe2672105c009036107f6599867f14890766526867f16ad0746344805c809700240d5800b009506ae00481aa839b0004005822280130dcc004417f8a4203f61289260801300540bf81cd00122324183906301f90736004821682ff002446480dd001223fc4818007120e37dc41487d70ae623e40e688fd22d205fa0e6c903120e23fc47c868111f615cc05284091e260fc40bfc377029f07fc45e8e4480eb01d40bf40a18c361c04134801e801300540e68009014207640e680a1001216544e889c30da6001c4e385590b421bac0de882706f61f84318814f1382087410c414f800e1b4c37588270fc21b8c26c933f011a0fa40a4851c814307344e18009000e02844de814f043e1b8c2b587770c8209a43c140a1839a270c00389bd043e002400381cd13861b4c4e3855904321bac41387e11e7202844e885a120c20dec318821b21f9028610c86e30c2a0284169871e839b002406ec6e304ca4cec2424071808e01060e881c0801300540e689cb1386010406e8007137a01c42ad83f11e2615ac4e083c7039e00220e8c2e523cd07361a780dd81fe010400380dd138626f42ad86eb10521f5c0a789cb07e207348b489c0839b15ac052857681bb053c00381cd10e607448b588290fae03740fe867b22d22cca0fec67b16490746020814f03ba03de263809b060a03da0e6c1cd00af08d402b41cd808215ac05287fb0c3207f2043c56b014a1b7c37b85c3041602ec04382350c31037633d8b0280830054020408784c20bfa020c0870082001c4e389c30ab203fc04fc6eb10521f5c4e09169137901060038087138e270c2ac80ff0dd6086402088270fc23ce42d1809f097a1e8a020c377000e03fc04389c71386156410c86eb1062201441487d701ba01040e640dd8c2a0282020c00701fe021c4e389c30ab2086437588270fc23ce4020809f93a241842d0837b03c2428c31886bb034200ac0aa8091a61e1f42020c087000e03fc4e389c30ab208644de86eb10521fac36f81d1013e0f3c93f83d70c32088415082d1008200ac06e87608083009430880910776010418984ff1025089e015841d044d08866a8829d02eb1d84015409f86de0d1433d81e102ea027c092c1d3024a0b020e8c087000e03fc4e389c30ab21bac4148809044207441de861d0bfa19ec5ab41d1810e0dbc00380ff138e270c2ac82190dd620a43f583450cf60b3c0bac47f087a0a02043c377069e021c07f814f0eea001c37588290fae20c440281cc810f0ddc1a78229000e05d40e8836f010e015c125867500ba1fcc35f82488497001c0ba81d1010e015c87e841d06de428c35d8239005509260fb81d304c21d82043c00702ea07441b7809701fe1bac4148809044219d4043869b02360ef430e867b0bf617f43f98c48810f001c0ba81d10cea0dbc02e8235083a05cc04386bb0473068c049417582ea08a619281fd84ba08ac048848482eb185401886df03fa12740238057083a1dfc069836f044e00ac41d83cf02ea245428986f681a7034c42680bb0195015e03b8056844f0c9c0aa8125056507f604b800701fe1bac4148809044208d40a7822706de07f2113c6df000e034c42684df017617ec065861d01360ef49dc811a83fb089c0e981fc844f0c9c092841683b319d44e681d90431088e36786d31435087e0d689c0843b168c10dc60903c2428c17b86bb0341086634089be840f1b942b481591e7a151c2e08206842f19ec485421386761c74105c62d01961c2c04d80f682d315ac05282650dc61d843bb80870416084c1ca832302d21dec365421381924592105c2651c263884192851684131b8c1e6420189c61a6c29a86bb0e4d07f600590fc80af027c09983d700ad07de0e9832702aa49120e9d0a3005505ce0b983cf08a20b1423f41d18d02074a056c395015907363ba86750cf62ccc5a4898900ba2c947cb81ed077a179c9a884a51f3e2cfa0e5c38b0e6506fe012832504ba4b2a0d4c1cb08fa113443741998d8a07340cc830881a7)))) (q (q (ReplayFast.packedGroup 6 0x33c004890516a605646f0883123d620145a882050022012c6f88597029606f4587837b261e1fca025c009120a08145a680070ac62d4c6f08831100a209c79c81c323d601b40258323025a0dec0348b388097020c0ac8019009501b658782030b3a052a025c1c500ee04ac0bc81e510f212940d44011801a0024482800716a608142b18de1104e3ce4008804b064604b41bd81191f89012e0068009000e158c5a9801109d23784418880523d624140258019076e01b48e28b0f0b2e052a036c453277500466f08831100a15144298b38801b158c003800d002205ac2a086eb105e209c4058f390fc227444e189cb20c20fc42d0837b02fe0ce2008c009139200360068563000e00440b5808f0a8207ac375882710623ce4036856d1e2602cc06a8603102a02a473b8f0d1a5a3c6c2358b1107e22c2206ac56301ae0fc406a8b5881af017433c8a4481ab20140ae40b38ac6173c59a8f2680db0034008816b000e158c2a086eb10622014430808f26264c740158619008a03e4036811b0cba137c0598155234a041c0ed83471e7e4b22059c8fb095a05c2036c011001a011407c886126264c74015808f02d6001c2b1854123a64b2405986bb03e60554036834700fe05e40f28b3509a902ce2b185410dd6209c3f08901120e24342b99299029d01163cf857301490046008874f23d500462b1800700121504375883100222d4c58f86b71659004600385630a821bac418880500122d4c0088b0f029616843428a9e802300240068011120a47ac06a80450fe5004600385630a8200245a981b303dd003610c80cf001a1b8c1328fbb043d00360038563019e4a0437588311666003459286b716bd003605980cf1216087c00680f9047a08bc06b86030cd2116430c802b0d76469400883788167033c599821f000e158c94086eb1062201441387e1016608840a5822304762c9474b82288477033c4858125046b19e402e4229983e302435b8c4a84472fac5ee8bef25322f82110caab154a2afc94c8ac4843f00245a8416b8dc641940b540ed897a18ac065855d0dbe03b210ec3d9035e1e44122412990c24c4c98e800d0251067636f86f925920e2c7d2412990ca046c01581290339086e33c89cc830738641dc41338d0a23ea006c4e3014a0f542b98c01108e060c08d81330019011635f8044842f0ef473b40ed872612dc10b80ed26a5085e96486f70a464df2105c86126264c7401586bb02aa09da104c6d5114107f62198f1483ef180c98241f3847a08bc98e86bb083a024c40341df90ee03e201cc0391a81033e067867f149104961ea8877180208f409241d99d4e099411e8700819f033c10b41c3801224140258b1e825f04bc20e8ec30582142430c8194801b113c00640cf8d4200240ec867f0ce6292c02e80cf0fa623840e180c2819f19cc02e8563001219fc52584b10cfe1a840fe80cf018507662b180070962002433f867d0ce6292c5298f9b0b3a291c0ec85a10c023a9c132930703be4a6c200880683b312c42b1867f14a6378441888050bce209c79c86a103b20e6c68041c38aba020c058c94b0056201c1ec80b0819f180c2bf87f3087a070c52340a5814a033c2db93a0839716840e541eb833649fc31041df950e205455141cb8d6e3a5c42187e31006057200cc019004e056c063c0c70d710706310862300aa0afa0dcc26f07fe0ed20d8c7df0cfe19cc4d941af87a20f6430c41ab8d5e474435641a7a5c61aba0d0c36d032f09ac1ca418f8dc64e3479f933a83131c543ea4181913a0e6c56140fd86f603f20b8c5e70bc24d6c462416f864e07ca06ec32501b905962dd844b0a2102f613280bd1bf612f438485cb0d6203bc6c8415d8b42178c83041198b2e37c2089c265041103a636f81ca81cf05c40cb85f881a7034c073809b2771039e02b86190dbe138c0698189093903961b7800b0c320374113845301a607ac2ec849c802f08ac12e829b002d0376115811881ab06bc3f9404589c6068441d86190f123504005875b09be011412e82610056184c8d281f6808b0d241a6816f008a485c1b08394808b138c914401784ba0114733401182aa1d7a004c011002e002c0048683118d033636f838b0af102be2659292802f0044004868311c10046008818f0012086c0d580090022005c07981b0802f02bc30a80090022012c0d58007002e04ec1e081b0802f477c33a868312da292452981ed0d9e378426a88310b3a201452384e9002d02be00881ab0c2a002402580af23be1a0c0d88a3f0d061854004804b000e47ac066813b078103365298de110521f5c0dc837101f60e0451e40af810605642b4818103ea42d414a935300ee0934065826125224c04840827e81070c940ef404b80963504326832504d24972025c4e10ace3edc0ac86e5008e0574057404386da13141ba800b0e5615ac24d81d504760392008c01106ea012c0048043010619d433d86830002002c4db89a9136a25744d9836d0226268425c89aa813f03342aa8950810707341ba80010016002400382550dd620c44028683136e26a44d687b512b9010e008800b0096002430a872b008615ac3c1801b04fa160c06a404380960044005800906da0dd400080070cea1a0c02189b7134626a486289b30ab603ea021c9b7135a25744d589a1218a020a008c0110086270c07480070da6) (q (ReplayFast.packedGroup 6 0x1c0274027801201145a98afd168612c4006801f00ae2cb4001802701a6013e4208b38804f015c06e80e5004e074a022c009165a2d0c00486cf15fa00862d08fd0803f007c47d867d1215007e00683770042007c006890b11f248ac11b88b5008a0fe42b8814100d21b7c1b783a90dee06fc0d180650b861c2c02782ad05a2026c25e80ca809f118c15781dd0076131c62880a3009e23dc0408caf0d4e32e2034c3f911f248ac483890b0c9e029c3018e770fe60ef48b58901213a23f2031c10d0d950116006823707aa189a010c00d06ee008400f800d046e03e2010c00d003e48ac2b991f7116a23e4052890301fe242c8c688fd096220c440281ed10f1007e0048904801b002400680b3008a15a400f89c9072e3a9c058401f816601140ac800d030e15a40038009040e018c85a818b003e07d4047817d03862bf459c8b53022a1584010401f810605642b480f3008e007c2394063801a011405981590ad2018c03b8063001a02cc02281590ad2011c0418473040e027200fc05b003d018e00680450166081c2b4818b019a016c04c4045808a4be40068069001201144e480b3098a01c40fa808f00c617d429f86df097a4f6c03580af019501c60348009008a27240b580b3001a01c436f84bd08760de444181b901d101c60228069001227240b589cb138626f42ad800d098a02cc00389d1015237848f781e7104e165c96089c080d30864022c00d008a02cc03488610b0603e411e87fd263101a60048a4b00d21a145874069801a160c022c0c3001a02cc066804500c601c4035806880e30334038881500d30174339806880e3003405980cd008a018c439800722d6209c3f091c101ae01c433f8b3316062cfc94c8b5680e328fc5238a4525322932022c0c3019a02cc003800d2382033c022807101aa035e529867f16bd0356439916b104e1f8406a8b3300d22d5c40a8b3f25322c0a06ad16b10521fac33f867300ba180c40a8669148e10f426d857b0b522912067c56b014903360048b510cfe292a05ec6d30ab6463441387e1105e202c00383f123121a2c28f80fd0c7102ce4708133001a02cc2c1890a816719fc47040b182b20362054c1f902721acc96f92e1216e16c41a3815502da0de42f89095240d027602d818b003d01de0fa935302fa0a54073401f803e05642b481f101e201dc015873705910266041801f0ad202649c7935303ea07c204cc07708ed01ce2b2803480d707d429f83710dbe0774301894b0132131c04e8fcb0c3201ac3658111024101b61de8faa808b047c1bc4039895e0472008c7e10a3d0036008800d13790046008800d15f500460068039002200c440c8044802300e400880a900d900e60088039103201b60068045846a28fa01cc01100720034003808f012e05ac57b8b0512f215042d0873e807300340398b02802300340048afc801b00344e3800d019e00245a18b4910c2004425e819d007218ac38486b508ce2a2201cc011023e003459580091686240c0678b49002216540f5809710c2067425e82a7000e01142b68f131d560fc41454011801200345a188611206001c00881d90072477c40c806d06464c040e082510bf602c45578679187502c63688df7105e202c31a805d0d1e2d2a036c009001a2d0c0598011801a00245a18007012e05ac0f58b2b002215b478983f1168900460088009001a2d0c481879f151100460068b2b012e001c8b588290fae00245a1816b03d639dc1de80110ada3c4c1f88f9717f50046004800d1686033c5a48821047a39dc301816b03d6023c430890303e6082c98e86970a0a18640aa8195002246942e792c9062a0d1c03f81791f8606d40fe401183b60adc1a3400d819e0034008806d119226744e780b10436157425e83930f6203b2058c99d043602a636f86f925921bdc2bf838b26ee12842c285cc80db0044025c009139100460068011009612f4430819d00da18ac2eb406d801a0044430819d0dbe01b4191838b019a0d2c0aa80a880db0044006804b0b2a07ac43084bd033a0a9c2b18007016201142b68f131d5601b4145404590c2067436f931302524c740228227025e03e2058c011001a012c2ca81eb10c206742b18007120e15cc789806d87e2035a025c011001a033c485804b03b201a4041855d02760a9430187d3217e0f9c32c80b110b9012e0678069000e033c599801100962c9410b81468097242c09280c2802300340678009120a2d4402580bd0aba2d343688010809700240068757082a047c008c0070ac61bac41888050012033c5a8800d23d612f436f80090dee1e3c2cb84a10772052c587400d8022003402589cd0cf22672025c00913922324301806d23b6012a036c603031e0402025c821211639dc10e885c8023003400888610096294c06a83230382180c11a404b801a004402588610ac6001c6f0882f104e202c79c80d50646070430191d310c20c8c0e086030c0a17ec36286cf101e1b94003929700da056c1a6876f00b209441bd8fc50306165c2ce854d148e0fa433c86371859035600680110167206400c80a9a3a601b6430929708ed012e0678b5f001a0044067890b00960c8c096835f00d1012e00385631bc2209c79c800d0022033c48581d90096033c034c7d900b9012e04181590c06239c0c9857f01124a441f382a30f3900460068563000e) (ReplayFast.packedGroup 6 0x34000836d142a28c44f28a0d000e0e042aa81bd0cf216a4516801301f62872006c01100060004006800b06da1cac09a8373002e010c93487ac802f002450a8a2512d228c44f28a2b0b4207b42ac83810411004600183730006002400589af0cfe28ba006c00b0012235a001c00d06ee004400d90b50036005c0068009002201ac00189c9004205642b48601014201fc310402182b215a430086e300e645047538231020a031419580c680370024008806b0006272400b8601137a00344e1801b0b2a3a9c0db89d1046209042c187fd137e3e541ef89c11e1a162c91991bb0e7a1f549dd89cd0fd20be44e2401b8006004403589c3002e26f400689cf003627042a984d900421c7429f833b138a032c0fc80870c5a026c2fa847d0902165c21e83bd086d008600189c3137a005c4e7801b1382154c4e88087001201ac00189c90c02003431083bd1d4e090498186d70dc60fbc0d78065051a05544e2834b0b52427c1bd818880370024008806b00062724300800d0ad644f443687fd137e07843df40178012004403580031392005c2b4815900b602fc0c581f100ea020200bc007002e004400681cf002e004400189bd138600844e0855313961b641f88009139200344e8836f003600944df83c51f563f7c08e4025937a0fc436c89c10aa647bc2cb8e970fca202c8b689cd007601b41d7401b80d6004400189d10aa6272c36c83f1003626fc1e29233023a3eac3ed84a50b2e202c07185f122da05b404889cc803701ac00881f9000627442a989cb0db200244e484c50036479c2cb8e970fca202c8b689cd0c064bd405c857e80370044035800d0006131407189d113961b640b6930f068e354433589cd22da20343f39299138a05941c64017800601ac01089c1139626f44e183f10012272400689cf0c9e005c98183bd0036274436f8059007226fa00dc64f0aa6006a010c009002201ac00189c9001a012c98187fc80371a2c26c83f10db23e5c7d5811d0fb61f542d784b50f7a202c79c87e1087202ac68086470a3d005e313862104821eea008c00d06ee003400a80030042005c4e189c7012e009c4e080110dc616540db860113a20ef42d086d724a23eaa008c021002e009c2b68003012e26f44e189c7001a0abc4e583f100ee1b7c25e836f0022006c01280290c0e08c4192804517c6051420481fb08ce3c2c6ba819f249a12cc6fc8083006e346a008c0030042270c4de8097004e272c03b84bd0dbe1b641f889c10ada2324006826f00d213641de80591f2e01fc3ea8149002101de4e089c703962742013c021001a0e24010800d2606000c0068027097a1b7c01088c904de01a41e983db00ad009e010800d004e0094118818c804f000c01089c7138627442d089cb0db226f41f8809711920034013886d137e12b48f6877d10061ffc1bd87e31e7214849028149139a1f141a34027801a0084013800311924c7435d8089048200ac0aa836f00e301c403b4089919203640aa818c802f005c00693030041020e192823101360b1c065826723ad01fe04a8074802f003400a8003002e26fc33e89ce802f008400b86e301061804035800d1d4e3eec1f7807f00ca05540a640838ada005c0358003139e020c043c67d137d020e010800d004e000c28583d50a1a1aec0b98673139901a6310860500d1005e0068015001a000c010806b002e271c4de8bab0ada07ac04189cf0962021c36f80891dd6022c9e88fd901d60b62044c813030a01642664087939e26f40f58083010e3bac044808b850a189a044cfd9016d021e4de8813030a133423892ef06de0a4c2c881b52111020e06080c909a60b8c9e888128103041431240718e4a05b4137928880af186402b405987a206bc1ec8056802f009c025931d0f3e00ac30c86bb012605541d180d900b21b7c1b782c300ee005c038407782f21e2c03f8f25068d01c63b18d232592117c149406b80062322027c6c50c0a013a034c6210c4e1afc120817480cb4c0c015824105f5016608280d880af00ac0aa876125860d2a027c6e50c321f240154017a6064c74025802b02b6005c02c826e809709041ed8626808b181c1188624804f1b1489e841c8043012c001c00d002a000a00fc0890159005e372816e800700341a78021009e003400182372456007c00b80f910ee00840228007014e2c0c5928b5f004e0ef40a340278dbe08dc31286c7004d01164398045009f01743398b32808b001c6f088290fae029c5818b251f2e0ef431285fb03a2054c5ab402781ee02ec9ed80ca802f005c0138b32802f1b4c0038027002e15b45d5800d000648ac11b8009008a0ef473b86250bf6066c5928b030dd60f24417880b16ae01740a983f10d22397c44f8636808b001c59281471605009e00680030116029a010c00d0116000a00bc00d003e000c11b81de8007000c00481a48007007c006800301ee005c0108113225100860ee800916a62d445a68b2d15fa002458f84d90179005e00f800d0006005c1098168802f003400f80030ad61e0c115825d00ae00245968afd16a2021c1418b53002e2ec40b3834706f62d342ad9188800700341bb800915fa2d0c5968b510962009c2b6800300422d4c0eb80a680431b5c01040038aae000c5a68f2107e233bc789402780122d0c57e8b2d003e12c40228b530dbe009c13287610402))) (q (ReplayFast.packedGroup 6 0x9c3d9801706ee003c34083f100861bc4029804e802b185401885630002000c3d98681078e00ec0218027070e013c84f87dd1062471c007859500cd003600680570056009432a803b004e000c02b80250f660144006802b009a157c33d80410d061a046f0804310521f5c024804f01f6005400c8a5480af000c0e3403b8caa06b2006c003007a0dd4001803d00263edc02887b30cb6013401380690ab216846f08831100a015c564814b008604dc006803b009d00362ac8de1106220142d0814b104e1f8462281bd05ce1b3c26e800d25323f441f5819080af15646f08831100a209c3f088290fd631142d081bd05ce1b3c26b84e3011a146c02784952106210402b885280d3000c2a840678cf60102032c0010c96194c00785950081018e000804c80b7159c12f816080b300f4014405781be057a011c023067d0036369800c80ab000c4eb405380321242028c00303d1013e0018ad0809b000c569404b8006012c1d486c126aa22ac1d486bf0815012e2de86fc808f02d407c40238032008a002c003000a1eca022c0330035010e0018aca800b160c2bf8821000a423c96440198032010c1b783710835010e225825a80330db400d40138032004a003c4db000d01060018ada807706643f940398cf600a41b9867f0cf6292c00581ba806f000c566800b13b100ce11b8821002100be2d58256805b000c4ee401980160062015c003159900a60018ad4804f000c5674021804200960018ac88043000c00589d48037000c4dc40058d5a0094301800509964f2c37a4005804a39dc4108055075a126463f80210c063c3481f84cf09c6438c0778027000a083435e83190206042400d873902f247ea00dc66316e9001600180251cee0eb424c8603104231fc78684e30042438c0138f810c86006c37380251042001411782331371001601286031cee208424c8c7f1e1a138c01090e3004e1b841d684cf01ea03bc002823f04e2232a013c6cb0422043c35e4025a37e1e4c55b401b80361bf435680218d3a1aba00dd1930035007e00180011371006e91a86fc8033000c465401780220dc41bb89268027000c47a401180061eca007c00315ad00362ac91b0801303041c8400790521fac0a8400581822582001c005000e000c18d925b00121804558929b073a0d74313800100a6006c0154009800e000c002800d0f0e042c1b68001032d001600386e5000600140bd810b02b20db47e78001003d00160018007000a0044004800b00a2003a008c003000e0014004836d00021b94313801905f6036c0a1400f8466013c1ce40098636002c19b82330486013c15f4005800e000c0058009001a0dd40bd81770f0e042c10a836d06ba0dcc4d7800101c24b8c7f282df0009001e00386e3001e1804001831b1d4e06dc11980010de6176c0d08062801f0024001800b000e235c007812302621c1c3718d3b0006001c37180090016235c007813506360af4009400f8006002c003801100020c6c1b68373001e1b8c0d3834880270024001800b000e004446b813500020dd408a8013056a09b49c4804706e61e62007c0030016001c008837306360cdc0ea86e306da049c135919d001e01343dc91cc8023000c000800700060c6c0088ab1002e006e300831b04660db403340178006001c3718011002e006c18d82b521d20cd4313401b80060c6c0038017022e004413486010dc62ac4947830100360dd4332813e80370dd4451401780060004001831b00220cdc1218233000e180437180170bb61e6c9834017800e1b8c008800306360cdc300836d0466065c0318024801b0024001800b11ad001e0018375000e000c19a800300660032003c003001a0dcc18d8337002e006c01080290466090c3fe800b020a0524003809f039a002c37580791052209c3eb87e1004e1a144f58a0105d627ea014c31b066e002c082815510d10086006800306360cdc11982430036002c01087c7027a000c18d800d0002005c00d80210b060cdc11982430ffa002c1b9836d0a9e073400386eb0e1e20a441387d70fc201e401386850cf227ac50089fb14060fc494c87cf1ab627f40a4828d03b60d1a013c0271349008600b801b001a000c18d83370466090c3fe837300424b645464021801a000c18d801b00160cdc119824306e60db41f7886900ae1b04010800b0361008640a82388037005c001831b001a0cdc121823306e6006c39680210082000c00583f9000e01bc6f088d110521a143eb80279346269c91989a88043002c1b683f9000e01bc6f088271e72236446e928d1199006e2b880030636003419b824304660db4000837300160b0430f83d502c61f1c00d9365034e0d1a00dc31b00160cdc2a7836d0002001c0378de111a2209c33b8f390d0a006c8718597218a06f200dc01b155200bc3b38aa280374f2c7c9866a802f0084001800d0002005c00d831b066e090c1b9836d00160b5408281550d46009c1a1862100022eac121823306e6002c251921b000e3bd46968eab05764312013c00306360cdc005810502aa090c3518233004b15f431040218006003400080170ada006e18d8337048608cc1b6800b083a3b0c284807102aa123a00bc003001a005c5db856f001607fc45880071c89005e18d802d066d003600183730019004e0048a15144a28c40c08a0c801b0024001800b135e) (q (ReplayFast.packedGroup 5 0x201c1de801b00be2e3441788310f7a2014007800b1e5e052c3e185970ace055c2a5400780320044000834f003a005c004801f00ba208400d8b8d0c060014004804d159a2b7451d80070d0a003440a8aca803f196c3d940018f66005c00080410cfa002a000c01f0032004400080cf00250006008800100a2004400e8021004a158401b40258d9e1bac41487d7102a003473b83bd213e00da00fc0170042007c011c5630099007e00c80110046007c07c4023804600440008603003a005c0268051006e378400388150019008e00881f7003200443018047003f08dc068401d802e008432b80410022018400b801d0042194400c800f0037180c39e808525d5006600d8017802200c413a40118022071c008803d06ee078a005c04300160152008c029001600b2006c04f0006002c4ed40098022003400f8001801200640008017009a00ac020800f0abe463c10b88290fae157c00c80010082427c33e8f97009e010c1c38026802f005c01180110afe4b243008001003643d49158ea7047a0ecc7bb8225041e01ea00fc00100060162006c371000200240068029004a000c3d986030fe6005c001837701f2007c117822d25921eca012c3770012003400080290012000c3d98001009a00ac2af8001009e39dc11283bd001e427c8a8802480470024006803a8013008c1bb802f001200d2017c0030cfe000451d40098046005c00193db00961ecc85a86f90b061bdc03e802f06e20022011c001000600ac3d9803d005242d40028603004e010401286572316051a00bc6df002e0ddc01e8001008a00a200bc0170002008c0198005018500ce00080230dbe072456a4023802e008c35f8001006600e43349063089a1c2400d403980720102019c0170dbe00040028041003600cc33f8a3a806b00040204017806e00d400b867d0002010a01ac00d0dbe1ecc0008035007700040144017801a000401486df002e1ecc00080358032010200bc03900021b6c01a803b10521f5c36f87b30826005c1de909f009d00ee8c7800e802f018c36f87b30826118c32d800d006a000436e86cd04f21bac41487d70fd6009c27d8f97007e005c4208f3109560b5a01ac6dd175500c61b9800b0022180c9e581aa802b1abc00a8005006200d417486ac806b0dac37b4015802a124c1ea8019000618ac7fe803500b64ba423c847f099244fa00ac3d5000a005423c847f0992223c2868b411fc9005600083d500620064002801506f22d047a586f680630064011c6df0f65006600f857f0d5a1abc24c8708802f00040274015a326008a006c00d00020134033800300ca18540188001007a004c00a802b1f6e) (ReplayFast.packedGroup 1 0x6005c00880210002001401187b300220004002801700320d3c0038015009a004c3cf81df263a007401086031cee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38729 : (runProg 6 (evenMask 217) (s38729,get4 s38729 0) p38729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h69 h79 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s38729 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z5143 u20 20),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1805,Z5773,Z1805,Z1805⟩,⟨(R u121 Z2535 121),(R Z7387 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4295 u26 26),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1019 u116 116),(R Z5254 u100 100),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6833,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7620,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4791 u12 12) u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z5359 u26 26) u100 100),Z1212,Z1212⟩,⟨Z2166,Z6976,Z2166,Z2166⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R Z597 u92 92),(R Z4945 u26 26),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 Z1557 32),(R Z5493 u27 27),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7167,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5168 u20 20),Z864,Z864⟩,⟨Z1828,Z5810,Z1828,Z1828⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7440,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z294 u69 69),Z4603,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1062,Z5280,Z1062,Z1062⟩,⟨(R u71 Z2018 71),Z6865,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z7674,Z2878,Z2878⟩⟩,⟨⟨Z467,(R (R Z4840 u12 12) u100 100),Z467,Z467⟩,⟨(R u121 Z1271 121),(R Z5377 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,Z7024,Z2214,Z2214⟩,⟨Z3359,(R Z7844 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5059 u20 20),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5656 u100 100),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2407,Z7221,Z2407,Z2407⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5197 u26 26),Z909,Z909⟩,⟨Z1893,Z5854,Z1893,Z1893⟩,⟨(R (R Z2661 u116 116) u119 119),Z7479,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4747 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1104 94),Z5306,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2059,Z6886,Z2059,Z2059⟩,⟨(R u121 Z2956 121),(R Z7721 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z489,(R Z4875 u12 12),Z489,Z489⟩,⟨Z1385,(R Z5396 u26 26),Z1385,Z1385⟩,⟨Z2235,Z7062,Z2235,Z2235⟩,Z3417⟩,⟨⟨Z683,(R (R Z5078 u20 20) u26 26),Z683,Z683⟩,⟨Z1715,(R Z5682 u100 100),Z1715,Z1715⟩,⟨Z2433,(R Z7281 u116 116),Z2433,Z2433⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4189 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R Z5217 u27 27),Z948,Z948⟩,⟨(R Z1923 u69 69),Z6744,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u54 Z2729 54),Z7552,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4768 u12 12) u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z5329 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6913,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7780 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4906 u20 20) u27 27),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u94 Z1476 94),(R Z5421 u27 27),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u60 Z2256 60),Z7119,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R (R Z5099 u20 20) u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),Z5729,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7337,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5148 u20 20),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),Z5780,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2544 121),(R Z7394 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4330 u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,(R Z7628 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4795 u12 12) u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5364 u26 26),Z1224,Z1224⟩,⟨(R (R Z2185 u110 110) u122 122),Z6988,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3322,(R Z7813 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z605,(R Z4949 u26 26),Z605,Z605⟩,⟨Z1590,(R Z5498 u27 27),Z1590,Z1590⟩,⟨Z2336,Z7177,Z2336,Z2336⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z5175 u20 20),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1832,Z5823,Z1832,Z1832⟩,⟨Z2613,Z7457,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),Z4675,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),Z5288,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2035,Z6870,Z2035,Z2035⟩,⟨(R u54 Z2890 54),Z7682,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z476,(R (R Z4846 u12 12) u100 100),Z476,Z476⟩,⟨(R u121 Z1279 121),(R Z5382 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z7030 u119 119),Z2220,Z2220⟩,⟨Z3376,(R Z7850 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z652,(R Z5064 u20 20),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5660 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z7239,Z2413,Z2413⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3985 u12 12) u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z913,(R Z5201 u26 26),Z913,Z913⟩,⟨Z1898,Z5863,Z1898,Z1898⟩,⟨(R Z2665 u119 119),Z7495,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4752 u12 12) u20 20) u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1113 94),(R (R (R Z5315 u26 26) u27 27) u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2072,Z6890,Z2072,Z2072⟩,⟨(R u121 Z2963 121),(R Z7728 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4882 u12 12),Z493,Z493⟩,⟨(R Z1389 u92 92),(R Z5400 u26 26),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2239,Z7074,Z2239,Z2239⟩,Z3425⟩,⟨⟨(R u94 Z690 94),(R (R Z5082 u20 20) u26 26),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1727,(R Z5692 u100 100),Z1727,Z1727⟩,⟨Z2441,Z7294,Z2441,Z2441⟩,Z3670⟩⟩,⟨⟨⟨Z141,(R (R Z4254 u26 26) u27 27),Z141,Z141⟩,⟨Z958,(R Z5223 u100 100),Z958,Z958⟩,⟨Z1931,Z6760,Z1931,Z1931⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7561,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4774 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5334 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z6926,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u60 (R u28 Z3091 28) 60),(R Z7785 u116 116),(R u60 (R u28 Z3091 28) 60),(R u60 (R u28 Z3091 28) 60)⟩⟩,⟨⟨Z576,(R Z4915 u20 20),Z576,Z576⟩,⟨Z1487,(R Z5427 u27 27),Z1487,Z1487⟩,⟨Z2275,Z7141,Z2275,Z2275⟩,Z3471⟩,⟨⟨(R u32 Z772 32),(R Z5112 u20 20),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨Z2485,Z7349,Z2485,Z2485⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5154 u20 20),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5795,Z1820,Z1820⟩,⟨(R u121 Z2551 121),(R Z7409 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z4403,Z269,Z269⟩,⟨Z1047,Z5268,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z6855 u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,Z7652,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4801 u12 12) u27 27) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u96 96),(R Z5368 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,Z7005,Z2189,Z2189⟩,⟨Z3328,Z7827,Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z4965 u27 27),Z620,Z620⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5526 u100 100),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7185,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5182 u20 20),Z897,Z897⟩,⟨Z1836,Z5836,Z1836,Z1836⟩,⟨Z2632,Z7464,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4733 u12 12) u20 20),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5294,Z1077,Z1077⟩,⟨Z2047,Z6875,Z2047,Z2047⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),(R Z7703 u116 116),(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z480,(R Z4862 u12 12),Z480,Z480⟩,⟨(R u94 Z1320 94),(R Z5386 u26 26),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2224,Z7044,Z2224,Z2224⟩,Z3384⟩,⟨⟨Z663,(R Z5068 u20 20),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5668 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z7261,Z2423,Z2423⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4014 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z5205 u26 26),Z917,Z917⟩,⟨Z1903,Z6716,Z1903,Z1903⟩,⟨(R u60 Z2674 60),Z7516,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4757 u12 12) u20 20),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),(R (R Z5319 u26 26) u27 27),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2079 u100 100),Z6895,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u60 (R u57 Z3020 57) 60),Z7771,(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4888 u12 12),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1393,(R Z5405 u26 26),Z1393,Z1393⟩,⟨Z2243,Z7089,Z2243,Z2243⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R (R Z5087 u20 20) u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5697 u100 100),Z1744,Z1744⟩,⟨(R Z2451 u79 79),Z7300,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4270 u26 26),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z968,Z5232,Z968,Z968⟩,⟨Z1951,Z6775,Z1951,Z1951⟩,⟨(R (R Z2771 u119 119) u125 125),Z7597,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4779 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5339 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6939,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7789 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z583,Z4931,Z583,Z583⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5461 u27 27),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7148,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3491⟩,⟨⟨(R Z780 u12 12),(R (R Z5132 u20 20) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,Z5754,Z1773,Z1773⟩,⟨(R (R Z2501 u110 110) u128 128),Z7367,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5162 u20 20),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z5803,Z1824,Z1824⟩,⟨(R u54 Z2572 54),Z7428,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z288,Z4554,Z288,Z288⟩,⟨Z1053,Z5273,Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z6859,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,Z7667,Z2848,Z2848⟩⟩,⟨⟨Z458,(R (R Z4812 u12 12) u27 27),Z458,Z458⟩,⟨(R u57 Z1253 57),(R Z5373 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z7016,Z2207,Z2207⟩,⟨Z3352,Z7837,Z3352,Z3352⟩⟩,⟨⟨Z632,Z5044,Z632,Z632⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5572,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2402,Z7199,Z2402,Z2402⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R Z5191 u20 20),Z904,Z904⟩,⟨Z1842,Z5842,Z1842,Z1842⟩,⟨Z2638,Z7475,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4739 u12 12) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1083 54),Z5300,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2053,(R Z6880 u119 119),Z2053,Z2053⟩,⟨(R u57 Z2941 57),Z7714,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,(R Z4869 u12 12),Z485,Z485⟩,⟨Z1378,(R Z5391 u26 26),Z1378,Z1378⟩,⟨Z2230,Z7053,Z2230,Z2230⟩,Z3390⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5073 u20 20) u26 26) u27 27),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5674 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z7274,Z2428,Z2428⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4126 u20 20) u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5211 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1914,Z6732,Z1914,Z1914⟩,⟨(R Z2689 u20 20),Z7533,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4763 u12 12) u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R (R Z5323 u26 26) u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z6899 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7776,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z529,(R Z4895 u12 12),Z529,Z529⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5411 u26 26),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u60 Z2248 60),Z7109,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R (R Z5092 u20 20) u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5713,Z1757,Z1757⟩,⟨Z2459,Z7314,Z2459,Z2459⟩,Z3710⟩⟩,⟨⟨⟨Z184,(R Z4285 u26 26),Z184,Z184⟩,⟨Z1002,(R Z5250 u100 100),Z1002,Z1002⟩,⟨(R (R Z1971 u110 110) u118 118),Z6800,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7612,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z387,(R (R (R Z4787 u12 12) u26 26) u100 100),Z387,Z387⟩,⟨(R u32 Z1197 32),(R (R Z5355 u26 26) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6955,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7798,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4940 u26 26) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5472 u27 27),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2310,Z7159,Z2310,Z2310⟩,Z3501⟩,⟨⟨Z802,(R Z5138 u20 20),Z802,Z802⟩,⟨Z1789,Z5768,Z1789,Z1789⟩,⟨(R (R Z2506 u110 110) u128 128),Z7379,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5144 u20 20),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1808,Z5774,Z1808,Z1808⟩,⟨(R u121 Z2538 121),Z7388,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4298 u26 26),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5255 u100 100),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1977,Z6835,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7621 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4792 u12 12) u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1215,(R (R Z5360 u26 26) u100 100),Z1215,Z1215⟩,⟨Z2171,Z6978,Z2171,Z2171⟩,⟨Z3318,Z7808,Z3318,Z3318⟩⟩,⟨⟨(R Z598 u92 92),(R Z4946 u26 26),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 Z1562 32),(R Z5494 u27 27),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2321 u61 61),(R Z7168 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5169 u20 20),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1829,Z5815,Z1829,Z1829⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7442 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z295 u69 69),Z4619,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,Z5281,Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2884,Z7675,Z2884,Z2884⟩⟩,⟨⟨Z469,(R (R Z4842 u12 12) u100 100),Z469,Z469⟩,⟨(R u121 Z1274 121),(R Z5378 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,(R Z7025 u116 116),Z2216,Z2216⟩,⟨Z3372,(R Z7845 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5061 u20 20) u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1659,(R Z5657 u100 100),Z1659,Z1659⟩,⟨Z2409,Z7229,Z2409,Z2409⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,(R Z5198 u26 26),Z910,Z910⟩,⟨Z1894,Z5856,Z1894,Z1894⟩,⟨(R (R Z2662 u116 116) u119 119),Z7483,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4748 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1107 94),Z5307,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2064,Z6887,Z2064,Z2064⟩,⟨(R u121 Z2957 121),(R Z7722 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z490,(R Z4876 u12 12),Z490,Z490⟩,⟨Z1386,(R Z5397 u26 26),Z1386,Z1386⟩,⟨Z2236,Z7064,Z2236,Z2236⟩,Z3418⟩,⟨⟨(R u94 Z684 94),(R (R Z5079 u20 20) u26 26),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1720,(R Z5686 u100 100),Z1720,Z1720⟩,⟨Z2435,Z7283,Z2435,Z2435⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4194 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,(R Z5218 u27 27),Z950,Z950⟩,⟨Z1924,Z6755,Z1924,Z1924⟩,⟨Z2735,Z7553,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4769 u12 12) u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5330 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6923,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7782,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4912 u20 20),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u94 Z1481 94),(R Z5423 u27 27),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u60 Z2259 60),Z7122,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3458⟩,⟨⟨(R u7 Z725 7),(R (R Z5101 u20 20) u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),Z5734,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7339,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5150 u20 20),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),Z5783,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2547 121),Z7402,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4342 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5262,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,Z7637,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4796 u12 12) u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1227,(R Z5365 u26 26),Z1227,Z1227⟩,⟨(R Z2186 u122 122),(R Z6990 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3323,Z7823,Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z4951 u26 26),Z609,Z609⟩,⟨Z1592,(R Z5499 u27 27),Z1592,Z1592⟩,⟨Z2339,Z7179,Z2339,Z2339⟩,Z3545⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z891,(R Z5178 u20 20),Z891,Z891⟩,⟨Z1833,Z5825,Z1833,Z1833⟩,⟨Z2619,(R Z7459 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),Z4695,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1074 u69 69),Z5289,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2038,Z6871,Z2038,Z2038⟩,⟨Z2897,(R Z7683 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z477,(R Z4852 u12 12),Z477,Z477⟩,⟨(R u121 Z1280 121),(R Z5383 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z7031,Z2221,Z2221⟩,⟨Z3378,(R (R Z7851 u116 116) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z653,(R Z5065 u20 20),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5663 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,Z7242,Z2415,Z2415⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3986 u12 12) u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z914,(R Z5202 u26 26),Z914,Z914⟩,⟨Z1899,Z5867,Z1899,Z1899⟩,⟨(R u60 Z2668 60),Z7506,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R (R Z4753 u12 12) u20 20) u27 27),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1114,(R (R Z5316 u26 26) u27 27),Z1114,Z1114⟩,⟨Z2076,Z6892,Z2076,Z2076⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7729 u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4883 u12 12),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1390 u92 92),(R Z5402 u26 26),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2240,Z7075,Z2240,Z2240⟩,Z3427⟩,⟨⟨(R u94 Z692 94),(R (R Z5083 u20 20) u26 26),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1729,(R Z5693 u100 100),Z1729,Z1729⟩,⟨Z2444,Z7296,Z2444,Z2444⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4255 u26 26) u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z961,Z5224,Z961,Z961⟩,⟨(R u54 Z1934 54),Z6764,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7562 u116 116),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4775 u12 12),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5335 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z6928,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u60 (R Z3092 u58 58) 60) u64 64),(R Z7786 u119 119),(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R u60 (R Z3092 u58 58) 60) u64 64)⟩⟩,⟨⟨Z577,(R Z4917 u20 20),Z577,Z577⟩,⟨(R Z1499 u125 125),(R (R Z5444 u27 27) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2281,Z7142,Z2281,Z2281⟩,Z3472⟩,⟨⟨Z773,(R (R Z5127 u20 20) u100 100),Z773,Z773⟩,⟨Z1767,Z5744,Z1767,Z1767⟩,⟨Z2487,Z7362,Z2487,Z2487⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5158 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5796,Z1821,Z1821⟩,⟨Z2556,Z7417,Z2556,Z2556⟩⟩,⟨⟨Z270,(R Z4494 u100 100),Z270,Z270⟩,⟨Z1048,Z5270,Z1048,Z1048⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2839,Z7654,Z2839,Z2839⟩⟩,⟨⟨Z436,(R (R Z4807 u12 12) u27 27),Z436,Z436⟩,⟨(R Z1233 u96 96),(R Z5369 u26 26),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2194,(R Z7007 u116 116),Z2194,Z2194⟩,⟨Z3337,(R Z7828 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4996 u100 100),Z621,Z621⟩,⟨(R (R Z1602 u79 79) u96 96),Z5538,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7193,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R Z5184 u20 20),Z899,Z899⟩,⟨Z1837,Z5838,Z1837,Z1837⟩,⟨Z2634,Z7468,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),(R Z4734 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨Z2048,(R Z6876 u116 116),Z2048,Z2048⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z7704 u119 119),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z481,(R Z4864 u12 12),Z481,Z481⟩,⟨Z1322,(R Z5387 u26 26),Z1322,Z1322⟩,⟨Z2225,Z7047,Z2225,Z2225⟩,Z3385⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5069 u20 20),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5669 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2425,Z7262,Z2425,Z2425⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4031 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5207 u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1905,Z6722,Z1905,Z1905⟩,⟨(R u60 Z2677 60),Z7518,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4758 u12 12) u20 20),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5320 u26 26) u27 27),Z1129,Z1129⟩,⟨(R Z2081 u100 100),Z6896,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u60 (R u57 Z3021 57) 60),Z7772,(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4889 u12 12),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1447,(R Z5407 u26 26),Z1447,Z1447⟩,⟨Z2244,Z7091,Z2244,Z2244⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R (R Z5088 u20 20) u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z5699 u100 100),Z1746,Z1746⟩,⟨(R Z2452 u79 79),Z7301,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4274 u26 26),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z969,(R Z5247 u100 100),Z969,Z969⟩,⟨Z1954,Z6787,Z1954,Z1954⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7599,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4781 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R Z5352 u26 26) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z6940,Z2131,Z2131⟩,⟨(R (R Z3233 u61 61) u64 64),Z7791,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4934,Z585,Z585⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5464 u27 27),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7152,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3495⟩,⟨⟨Z795,(R (R Z5133 u20 20) u100 100),Z795,Z795⟩,⟨Z1777,Z5755,Z1777,Z1777⟩,⟨(R (R Z2503 u110 110) u128 128),Z7371,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5164 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5804,Z1825,Z1825⟩,⟨Z2576,Z7430,Z2576,Z2576⟩⟩,⟨⟨Z289,Z4562,Z289,Z289⟩,⟨Z1054,Z5274,Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z6861 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2849,Z7669,Z2849,Z2849⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4822 u12 12),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1265 121),(R Z5374 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z7018,Z2210,Z2210⟩,⟨Z3353,(R Z7838 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z635,Z5046,Z635,Z635⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5573,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2403,Z7206,Z2403,Z2403⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R (R Z5193 u26 26) u27 27),Z905,Z905⟩,⟨Z1843,Z5843,Z1843,Z1843⟩,⟨Z2655,Z7476,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z4741 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1086 54),Z5302,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2054,(R Z6881 u116 116),Z2054,Z2054⟩,⟨(R u57 Z2945 57),Z7718,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,(R Z4870 u12 12),Z486,Z486⟩,⟨Z1379,(R Z5392 u26 26),Z1379,Z1379⟩,⟨Z2232,Z7059,Z2232,Z2232⟩,Z3412⟩,⟨⟨Z679,(R (R Z5074 u20 20) u26 26),Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5676 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,(R Z7276 u116 116),Z2429,Z2429⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4130 u20 20) u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z943 u27 27),(R Z5212 u27 27),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1919 u69 69),Z6733,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2719,Z7540,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4764 u12 12) u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R (R Z5324 u26 26) u27 27),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z6900 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7777,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z535,(R Z4898 u12 12),Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5412 u26 26),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u60 Z2250 60),Z7112,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3451⟩,⟨⟨(R u7 Z719 7),(R (R Z5094 u20 20) u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5717,Z1758,Z1758⟩,⟨Z2461,Z7316,Z2461,Z2461⟩,Z3712⟩⟩,⟨⟨⟨Z188,(R Z4286 u26 26),Z188,Z188⟩,⟨Z1008,(R Z5251 u100 100),Z1008,Z1008⟩,⟨(R Z1973 u118 118),Z6812,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7616 u116 116),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4788 u12 12) u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R (R Z5356 u26 26) u100 100),Z1198,Z1198⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6957 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7799,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z594,(R Z4941 u26 26),Z594,Z594⟩,⟨Z1553,(R Z5476 u27 27),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7161 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5139 u20 20),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1790,Z5769,Z1790,Z1790⟩,⟨Z2507,Z7383,Z2507,Z2507⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5145 u20 20),Z811,Z811⟩,⟨(R Z1813 u100 100),Z5775,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2541 121),Z7392,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4310 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5258,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),(R Z6838 u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7622 u119 119),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4793 u12 12) u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1220,(R (R Z5362 u26 26) u100 100),Z1220,Z1220⟩,⟨Z2177,(R Z6980 u116 116),Z2177,Z2177⟩,⟨Z3319,(R Z7810 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4947 u26 26),Z599,Z599⟩,⟨(R u32 Z1563 32),(R Z5495 u27 27),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2332,(R Z7169 u119 119),Z2332,Z2332⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z5172 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,Z5817,Z1830,Z1830⟩,⟨(R (R Z2611 u118 118) u122 122),Z7453,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z296 u69 69),Z4631,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),Z5282,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2030,(R Z6867 u116 116),Z2030,Z2030⟩,⟨Z2885,(R Z7676 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z470,(R (R Z4843 u12 12) u100 100),Z470,Z470⟩,⟨(R u121 Z1276 121),(R Z5379 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,(R Z7026 u119 119),Z2217,Z2217⟩,⟨Z3373,(R Z7846 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z650 u69 69),(R Z5062 u20 20),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),(R Z5658 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2411,Z7232,Z2411,Z2411⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3911 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z911,(R Z5199 u26 26),Z911,Z911⟩,⟨Z1895,Z5857,Z1895,Z1895⟩,⟨(R Z2663 u116 116),(R Z7484 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4750 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5311,Z1108,Z1108⟩,⟨Z2070,Z6888,Z2070,Z2070⟩,⟨(R u121 Z2961 121),Z7723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z491,(R Z4878 u12 12),Z491,Z491⟩,⟨Z1387,(R Z5398 u26 26),Z1387,Z1387⟩,⟨Z2237,(R Z7066 u116 116),Z2237,Z2237⟩,Z3422⟩,⟨⟨(R u94 Z686 94),(R (R Z5080 u20 20) u26 26),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1723,(R Z5687 u100 100),Z1723,Z1723⟩,⟨Z2438,Z7287,Z2438,Z2438⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4235,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,(R Z5219 u27 27),Z952,Z952⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z7554,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4772 u12 12) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5332 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6924,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7783,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z573,(R Z4913 u20 20),Z573,Z573⟩,⟨Z1484,(R Z5424 u27 27),Z1484,Z1484⟩,⟨Z2269,Z7124,Z2269,Z2269⟩,Z3469⟩,⟨⟨Z758,(R Z5109 u20 20),Z758,Z758⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R Z2479 u64 64),Z7347,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3791,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5151 u20 20),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5790,Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z7405,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,(R Z4346 u27 27),Z247,Z247⟩,⟨Z1044,Z5264,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2834,Z7639,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4798 u12 12) u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u96 96),(R Z5366 u26 26),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7001,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3325,Z7824,Z3325,Z3325⟩⟩,⟨⟨Z611,(R Z4952 u27 27),Z611,Z611⟩,⟨Z1594,(R Z5502 u27 27),Z1594,Z1594⟩,⟨(R (R Z2342 u110 110) u125 125),Z7182,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z892,(R Z5179 u20 20),Z892,Z892⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨Z2620,(R Z7460 u119 119),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z4699,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),Z5292,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2041,(R Z6873 u119 119),Z2041,Z2041⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z7699,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z478,(R Z4859 u12 12),Z478,Z478⟩,⟨Z1282,(R Z5384 u26 26),Z1282,Z1282⟩,⟨Z2222,(R Z7032 u116 116),Z2222,Z2222⟩,Z3380⟩,⟨⟨Z654,(R Z5066 u20 20),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5665 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2417,Z7244,Z2417,Z2417⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3990 u12 12) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R Z5203 u26 26),Z915,Z915⟩,⟨Z1900,Z6713,Z1900,Z1900⟩,⟨(R u60 Z2671 60),Z7508,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z334,(R (R Z4754 u12 12) u20 20),Z334,Z334⟩,⟨(R u94 Z1116 94),(R (R Z5317 u26 26) u27 27),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2077 u100 100),Z6893,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3018,Z7769,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),(R Z4885 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1391 u92 92),(R Z5403 u26 26),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2241,Z7076,Z2241,Z2241⟩,Z3428⟩,⟨⟨(R u94 Z695 94),(R (R Z5084 u20 20) u26 26),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1735,(R Z5694 u100 100),Z1735,Z1735⟩,⟨(R Z2449 u79 79),Z7298,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4258 u26 26),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z964,Z5229,Z964,Z964⟩,⟨(R u54 Z1936 54),Z6768,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7572,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4777 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5336 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z6937,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,Z7787,Z3211,Z3211⟩⟩,⟨⟨Z579,(R Z4921 u26 26),Z579,Z579⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5447 u27 27) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7143 u116 116),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3488⟩,⟨⟨(R u32 Z774 32),(R (R Z5128 u20 20) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1768,Z5747,Z1768,Z1768⟩,⟨Z2489,Z7364,Z2489,Z2489⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5159 u20 20),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5799,Z1822,Z1822⟩,⟨Z2560,Z7419,Z2560,Z2560⟩⟩,⟨⟨Z271,(R Z4495 u100 100),Z271,Z271⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z7656,Z2842,Z2842⟩⟩,⟨⟨Z440,(R (R Z4809 u12 12) u27 27),Z440,Z440⟩,⟨(R Z1234 u96 96),(R Z5370 u26 26),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2196,Z7010,Z2196,Z2196⟩,⟨Z3341,(R Z7830 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z623,Z5015,Z623,Z623⟩,⟨(R (R Z1603 u79 79) u96 96),Z5545,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2347 u125 125),Z7196,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,(R Z5187 u20 20),Z902,Z902⟩,⟨Z1838,Z5839,Z1838,Z1838⟩,⟨Z2635,Z7470,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4735 u12 12) u26 26),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u54 Z1080 54),Z5298,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2049,Z6878,Z2049,Z2049⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7706,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z482,(R Z4865 u12 12),Z482,Z482⟩,⟨(R u94 Z1331 94),(R Z5389 u26 26),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2226,Z7049,Z2226,Z2226⟩,Z3386⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5070 u20 20),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5671 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2426,(R Z7263 u116 116),Z2426,Z2426⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z5208 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1909,Z6725,Z1909,Z1909⟩,⟨(R u60 Z2680 60),(R Z7520 u116 116),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4761 u12 12) u20 20),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R (R Z5321 u26 26) u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z6897,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3029 57),(R Z7774 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,(R Z4890 u12 12),Z522,Z522⟩,⟨Z1461,(R Z5408 u26 26),Z1461,Z1461⟩,⟨(R u60 Z2245 60),Z7101,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5090 u20 20) u27 27) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5702 u100 100),Z1755,Z1755⟩,⟨(R Z2453 u79 79),Z7303,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3707⟩⟩,⟨⟨⟨Z179,(R Z4278 u26 26),Z179,Z179⟩,⟨Z997,(R Z5248 u100 100),Z997,Z997⟩,⟨Z1957,Z6789,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7603 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1177 u119 119),(R (R Z5353 u26 26) u100 100),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2136,Z6942,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7792 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z587,(R (R Z4937 u26 26) u27 27),Z587,Z587⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5466 u27 27),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7154,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3498⟩,⟨⟨Z797,(R (R Z5134 u20 20) u100 100),Z797,Z797⟩,⟨Z1787,Z5757,Z1787,Z1787⟩,⟨(R (R Z2504 u110 110) u128 128),Z7373,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5166 u20 20),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z5807,Z1826,Z1826⟩,⟨(R Z2584 u58 58),(R Z7432 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z291,Z4571,Z291,Z291⟩,⟨Z1056,Z5277,Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,(R Z7671 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4838 u12 12) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5375 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z7022,Z2212,Z2212⟩,⟨Z3355,(R Z7839 u119 119),Z3355,Z3355⟩⟩,⟨⟨Z644,(R (R Z5057 u20 20) u26 26),Z644,Z644⟩,⟨(R u32 Z1614 32),Z5574,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2404,Z7209,Z2404,Z2404⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z5194 u26 26),Z906,Z906⟩,⟨Z1871,Z5851,Z1871,Z1871⟩,⟨Z2659,(R Z7477 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R Z4742 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5303,Z1088,Z1088⟩,⟨Z2055,Z6884,Z2055,Z2055⟩,⟨(R u57 Z2947 57),Z7719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z487,(R Z4872 u12 12),Z487,Z487⟩,⟨Z1381,(R Z5393 u26 26),Z1381,Z1381⟩,⟨Z2233,Z7060,Z2233,Z2233⟩,Z3413⟩,⟨⟨Z680,(R (R (R Z5076 u20 20) u26 26) u100 100),Z680,Z680⟩,⟨Z1712,(R Z5677 u100 100),Z1712,Z1712⟩,⟨Z2430,Z7278,Z2430,Z2430⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4171 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R Z5214 u27 27),Z945,Z945⟩,⟨(R Z1920 u69 69),Z6739,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u54 Z2722 54),Z7546,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4765 u12 12) u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R Z5326 u26 26) u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6908,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3056 121),Z7778,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4904 u20 20),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5414 u26 26),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2253,Z7114,Z2253,Z2253⟩,Z3452⟩,⟨⟨(R u7 Z720 7),(R (R Z5096 u20 20) u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),Z5722,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2463,Z7326,Z2463,Z2463⟩,Z3713⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4287 u26 26),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1017 u92 92),(R Z5252 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6823,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7618,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4789 u12 12) u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R (R Z5357 u26 26) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6965,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7801 u116 116),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4942 u26 26),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 Z1555 32),(R Z5484 u27 27),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7162 u119 119),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R Z806 u79 79),(R Z5140 u20 20),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1791,Z5770,Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z7384,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5147 u20 20),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z5776,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2542 121),(R Z7393 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4322 u27 27) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5259,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z6848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z7627,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4794 u12 12) u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1221,(R Z5363 u26 26),Z1221,Z1221⟩,⟨(R (R Z2183 u110 110) u122 122),Z6986,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3321,Z7812,Z3321,Z3321⟩⟩,⟨⟨Z602,(R Z4948 u26 26),Z602,Z602⟩,⟨(R Z1579 u27 27),(R Z5496 u27 27),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2334,Z7173,Z2334,Z2334⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5173 u20 20),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1831,Z5820,Z1831,Z1831⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7455,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z297 u69 69),Z4655,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1072 u69 69),Z5286,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2032,Z6869,Z2032,Z2032⟩,⟨Z2888,(R Z7677 u119 119),Z2888,Z2888⟩⟩,⟨⟨Z473,(R (R Z4844 u12 12) u100 100),Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5381 u26 26),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z7027,Z2219,Z2219⟩,⟨Z3375,(R Z7849 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5063 u20 20),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5659 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,Z7234,Z2412,Z2412⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z912,(R Z5200 u26 26),Z912,Z912⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7485 u119 119),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4751 u12 12) u20 20),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1110 94),(R (R Z5313 u26 26) u27 27),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2071,Z6889,Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z7727,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z492,(R Z4879 u12 12),Z492,Z492⟩,⟨(R Z1388 u92 92),(R Z5399 u26 26),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2238,Z7073,Z2238,Z2238⟩,Z3424⟩,⟨⟨Z689,(R (R Z5081 u20 20) u26 26),Z689,Z689⟩,⟨Z1726,(R Z5689 u100 100),Z1726,Z1726⟩,⟨Z2439,(R Z7288 u116 116),Z2439,Z2439⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4253 u26 26) u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R Z5221 u27 27),Z954,Z954⟩,⟨Z1928,Z6758,Z1928,Z1928⟩,⟨Z2764,(R Z7556 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),(R Z4773 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5333 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6925,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u124 124),Z7784,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z574,(R Z4914 u20 20),Z574,Z574⟩,⟨Z1485,(R Z5425 u27 27),Z1485,Z1485⟩,⟨Z2272,Z7139,Z2272,Z2272⟩,Z3470⟩,⟨⟨(R u32 Z761 32),(R Z5111 u20 20),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1764 u100 100),Z5739,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7348,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5153 u20 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5793,Z1819,Z1819⟩,⟨(R u121 Z2550 121),Z7407,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,(R Z4351 u27 27),Z268,Z268⟩,⟨Z1046,Z5265,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z6854 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,(R Z7641 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4799 u12 12) u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1230 u96 96),(R Z5367 u26 26),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7003,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3326,(R Z7825 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z4960 u27 27),Z615,Z615⟩,⟨Z1597,(R Z5507 u27 27),Z1597,Z1597⟩,⟨(R (R Z2344 u110 110) u125 125),Z7184,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R Z5180 u20 20),Z894,Z894⟩,⟨Z1835,Z5831,Z1835,Z1835⟩,⟨Z2623,Z7462,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),Z4707,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨Z2042,Z6874,Z2042,Z2042⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),Z7701,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z479,(R Z4861 u12 12),Z479,Z479⟩,⟨(R u94 Z1319 94),(R Z5385 u26 26),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2223,(R Z7033 u119 119),Z2223,Z2223⟩,Z3382⟩,⟨⟨Z657,(R Z5067 u20 20),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5666 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2420,Z7259,Z2420,Z2420⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z916,(R Z5204 u26 26),Z916,Z916⟩,⟨Z1902,Z6715,Z1902,Z1902⟩,⟨Z2672,(R Z7510 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4756 u12 12) u20 20) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1119 94),(R (R Z5318 u26 26) u27 27),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2078 u100 100),Z6894,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u60 (R u57 Z3019 57) 60),Z7770,(R u60 (R u57 Z3019 57) 60),(R u60 (R u57 Z3019 57) 60)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4886 u12 12),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1392 u92 92),(R Z5404 u26 26),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2242,Z7078,Z2242,Z2242⟩,Z3430⟩,⟨⟨(R Z700 u110 110),(R (R Z5085 u20 20) u26 26),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1743,(R Z5695 u100 100),Z1743,Z1743⟩,⟨(R Z2450 u79 79),Z7299,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3691⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4266 u26 26) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z966,Z5231,Z966,Z966⟩,⟨Z1937,Z6773,Z1937,Z1937⟩,⟨(R (R Z2770 u118 118) u125 125),Z7582,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4778 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5337 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6938,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7788,Z3231,Z3231⟩⟩,⟨⟨Z581,(R Z4925 u100 100),Z581,Z581⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5448 u27 27) u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2291 u124 124),Z7146,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3489⟩,⟨⟨(R u32 Z778 32),(R (R Z5129 u20 20) u100 100),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1771,Z5751,Z1771,Z1771⟩,⟨Z2498,Z7366,Z2498,Z2498⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5161 u20 20),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z5802,Z1823,Z1823⟩,⟨(R u54 Z2567 54),(R Z7421 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z286,Z4535,Z286,Z286⟩,⟨Z1050,Z5272,Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z6858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,Z7661,Z2843,Z2843⟩⟩,⟨⟨Z447,(R (R Z4810 u12 12) u27 27),Z447,Z447⟩,⟨Z1235,(R Z5372 u26 26),Z1235,Z1235⟩,⟨Z2198,Z7012,Z2198,Z2198⟩,⟨Z3351,Z7833,Z3351,Z3351⟩⟩,⟨⟨Z625,Z5042,Z625,Z625⟩,⟨(R (R Z1604 u79 79) u96 96),Z5553,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2401,Z7198,Z2401,Z2401⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z903,(R Z5189 u20 20),Z903,Z903⟩,⟨Z1839,Z5840,Z1839,Z1839⟩,⟨Z2637,Z7474,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4736 u12 12) u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,Z5299,Z1082,Z1082⟩,⟨Z2052,(R Z6879 u116 116),Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z7712,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,(R Z4868 u12 12),Z484,Z484⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5390 u26 26),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2228,(R Z7051 u116 116),Z2228,Z2228⟩,Z3388⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5072 u20 20),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5673 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2427,Z7272,Z2427,Z2427⟩,Z3649⟩⟩,⟨⟨⟨Z87,Z4103,Z87,Z87⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5210 u27 27) u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1911,Z6727,Z1911,Z1911⟩,⟨(R u60 Z2683 60),Z7531,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4762 u12 12) u20 20),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u26 26) u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z7775 u119 119),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,(R Z4891 u12 12),Z523,Z523⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5409 u26 26),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2247,(R Z7105 u116 116),Z2247,Z2247⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R (R Z5091 u20 20) u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨Z2454,(R Z7305 u116 116),Z2454,Z2454⟩,Z3708⟩⟩,⟨⟨⟨Z181,(R Z4282 u26 26),Z181,Z181⟩,⟨Z999,(R Z5249 u100 100),Z999,Z999⟩,⟨Z1963,(R Z6791 u116 116),Z1963,Z1963⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7606,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z386,(R (R Z4785 u12 12) u26 26),Z386,Z386⟩,⟨Z1182,(R (R Z5354 u26 26) u100 100),Z1182,Z1182⟩,⟨Z2151,Z6953,Z2151,Z2151⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7794 u116 116),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z590,(R Z4938 u26 26),Z590,Z590⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5467 u27 27),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2295,Z7158,Z2295,Z2295⟩,Z3500⟩,⟨⟨Z799,(R (R Z5135 u20 20) u100 100),Z799,Z799⟩,⟨Z1788,Z5758,Z1788,Z1788⟩,⟨(R Z2505 u128 128),Z7377,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5167 u20 20),Z859,Z859⟩,⟨Z1827,Z5808,Z1827,Z1827⟩,⟨Z2596,Z7438,Z2596,Z2596⟩⟩,⟨⟨Z292,Z4594,Z292,Z292⟩,⟨Z1058,Z5279,Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z6864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,Z7673,Z2851,Z2851⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4839 u12 12) u100 100),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 Z1270 121),(R Z5376 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z7023,Z2213,Z2213⟩,⟨Z3357,Z7843,Z3357,Z3357⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5058 u20 20) u27 27),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5576,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2405,Z7211,Z2405,Z2405⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R (R Z5196 u26 26) u100 100),Z908,Z908⟩,⟨Z1879,Z5853,Z1879,Z1879⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7478 u119 119),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4745 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5304,Z1103,Z1103⟩,⟨Z2058,Z6885,Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z7720,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z488,(R Z4873 u12 12),Z488,Z488⟩,⟨Z1384,(R Z5394 u26 26),Z1384,Z1384⟩,⟨Z2234,Z7061,Z2234,Z2234⟩,Z3415⟩,⟨⟨(R u94 Z681 94),(R (R Z5077 u20 20) u26 26),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1714,(R Z5681 u100 100),Z1714,Z1714⟩,⟨Z2432,Z7279,Z2432,Z2432⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4177 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,(R Z5216 u27 27),Z947,Z947⟩,⟨(R Z1921 u69 69),Z6742,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u54 Z2723 54),Z7548,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4767 u12 12) u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R (R Z5328 u26 26) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z6911,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),Z7779,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4905 u20 20) u26 26),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u94 Z1475 94),(R Z5416 u26 26),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u60 Z2254 60),(R Z7116 u116 116),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3454⟩,⟨⟨(R u7 Z722 7),(R (R Z5098 u20 20) u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5726,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2472,Z7328,Z2472,Z2472⟩,Z3715⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4294 u26 26),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5253 u100 100),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6830,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7619,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4790 u12 12) u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,(R (R Z5358 u26 26) u100 100),Z1209,Z1209⟩,⟨Z2164,Z6967,Z2164,Z2164⟩,⟨(R (R Z3263 u119 119) u125 125),Z7803,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4944 u26 26),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 Z1556 32),(R Z5487 u27 27),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7163,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5142 u20 20),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1803,Z5771,Z1803,Z1803⟩,⟨(R u57 Z2518 57),(R Z7386 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38729 ok38729)
