import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s40388 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7010483405318030360596) (lf 90117)) (node (lf 121506840682645) (lf 7822338305145354944536) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 963870384271835190) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051161) (lf 1130494775062216712) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 352267) (lf 3539301) (lf 7453250302382673575962) (lf 352267)) (node (lf 10773348927598900822020) (lf 117658213859356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053954476615417994) (lf 13691240524) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1130525562327777302) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 85771236016156) (lf 7453277332776530870314) (lf 3422773267)) (node (lf 103915460010125) (lf 94566053527596) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1008918473428697164) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 1130514568956166192) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768341) (lf 117657073221718) (lf 18143619768341) (lf 18143619768341)) (node (lf 65425170161703) (lf 12080627764) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332377) (lf 117655798071382) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7969885227341442498568) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3227975) (lf 7969885233938512265236) (lf 1204359)) (node (lf 4228112411) (lf 963853891194765336) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 14227767354) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 666609718919331852) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112710479093893) (lf 3391859) (lf 1071975468905463834) (lf 112710479093893)) (node (lf 12282355879) (lf 918820094346887196) (lf 12282355879) (lf 12282355879)) (node (lf 114912724033677) (lf 14362280022) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935598) (lf 1130525562596212762) (lf 16040935598) (lf 16040935598))) (node (node (lf 46731190542357) (lf 100064886734902) (lf 7453367408067613327408) (lf 46731190542357)) (node (lf 16040452263) (lf 8633995055385167888428) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 112158642667596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 1130517868833275972) (lf 893021) (lf 893021))) (node (node (lf 5972959257) (lf 85772107743256) (lf 5972959257) (lf 5972959257)) (node (lf 8120606745) (lf 963869283820683316) (lf 8120606745) (lf 8120606745)) (node (lf 1008925627905638552) (lf 8053899354) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 8191075027137100775446) (lf 2483134469)) (node (lf 10625756950164884619280) (lf 1053925883742339096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277897) (lf 116554944118842) (lf 13356277897) (lf 13356277897)) (node (lf 15772442787) (lf 909804098395127820) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 3441021) (lf 7674755349754201849888) (lf 1433739)) (node (lf 10994736881380117200906) (lf 85769960767516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6375989319) (lf 15704342628) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 1130507971080994852) (lf 811091) (lf 811091))) (node (node (lf 117108257235077) (lf 13690830859) (lf 7674755366246876266558) (lf 117108257235077)) (node (lf 12282405043) (lf 94565516918828) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 8634085149367948017748) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 5460866824533992112136) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 774702707247513624) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 100061598400566) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 123153759010912) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 7010483400919983849484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3162463) (lf 8191210135125922136086) (lf 1368199)) (node (lf 6644097059) (lf 7527091322972686172188) (lf 6644097059) (lf 6644097059)) (node (lf 1777801) (lf 8053899322) (lf 1777801) (lf 1777801)) (node (lf 59930565173291) (lf 1130514567077117972) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5436219409) (lf 83572212318232) (lf 7453376408669798318116) (lf 5436219409)) (node (lf 59926403964941) (lf 85770363600924) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 954875277900152908) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056518695862450) (lf 1130525563401519142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47830836371475) (lf 1106032) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996995733) (lf 94566456623148) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068439) (lf 117654455795798) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 7010483398720960593928) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 10201022488) (lf 1286173) (lf 1286173)) (node (lf 1564854) (lf 918834386253217846) (lf 1564854) (lf 1564854)) (node (lf 69825498701911) (lf 128651317084266) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 8191210129628363997196) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 7969732111551181389844) (lf 155659)) (node (lf 121506572181645) (lf 7896161310237346398232) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1008906379606097974) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 1130512367248523272) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1400971) (lf 3457383) (lf 7453340374375221149722) (lf 1400971)) (node (lf 12148121765) (lf 10469818396) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 14227898452) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 1130494776270176282) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403094675) (lf 1008900883859898412) (lf 8191210146121038413866) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 1008918475173527628) (lf 14430134419) (lf 14430134419)) (node (lf 8121147481) (lf 138004682637360) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214797335) (lf 123154631262304) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322663) (lf 8265060178308352278580) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987498008) (lf 117656200806486) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3244303) (lf 1071967771115995144) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1071967771921301524) (lf 1335435)) (node (lf 6375858207) (lf 83570937511960) (lf 6375858207) (lf 6375858207)) (node (lf 56630151012419) (lf 819258) (lf 56630151012419) (lf 56630151012419)) (node (lf 9445746397716005191888) (lf 720652914045222924) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7969741125347505913888) (lf 7526974222789667537028)) (node (lf 1450151) (lf 954848889621086236) (lf 1450151) (lf 1450151)) (node (lf 8707854109071898132676) (lf 835674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344681134) (lf 1130496975696117792) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 83418980732527781374738436) (lf 918834388870463542) (lf 8191264192615101841456) (lf 83418980732527781374738436)) (node (lf 62125695672337) (lf 954857685714108460) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237781) (lf 963886875335639124) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105595) (lf 1130525565549002822) (lf 2105595) (lf 2105595))) (node (node (lf 119307280507029) (lf 702645111464624152) (lf 119307280507029) (lf 119307280507029)) (node (lf 33539064422427) (lf 98964502954036) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909840411) (lf 8053981274) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 1071938084570038284) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 7969732112650693017622) (lf 9463472261)) (node (lf 123705863938193) (lf 774704904525938716) (lf 123705863938193) (lf 123705863938193)) (node (lf 1777863) (lf 123151745499194) (lf 1777863) (lf 1777863)) (node (lf 59930162274341) (lf 1103500665357533196) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1695919) (lf 3359103) (lf 1071975469308117024) (lf 1695919)) (node (lf 783720904639398026) (lf 8634085118581622439964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 15704342630) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 1130514568150859812) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 14228217940) (lf 7969930293024530235454) (lf 117110136348821)) (node (lf 12282388627) (lf 8634085127377715462188) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 116555749556308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884832141374) (lf 5534689829625983565832) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 50029725442067) (lf 810731501850624024) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685058205) (lf 117659958689846) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 128650377511012) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 7453223273088327909388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188963496839159812) (lf 3318163) (lf 7674755344256643710998) (lf 1188963496839159812)) (node (lf 15235063971) (lf 819740902544556060) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 8053981242) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355992207901063921706) (lf 1130491477466808342) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 14026940557) (lf 1008889888743620632) (lf 7453250308979743342630) (lf 14026940557)) (node (lf 59926672416781) (lf 7822239236948668891180) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206735) (lf 954875279242330188) (lf 15101206735) (lf 15101206735)) (node (lf 958517) (lf 1130512369530224682) (lf 958517) (lf 958517))) (node (node (lf 10256777044239291973655) (lf 1138808) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1098981675319574676) (lf 954862082686664756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571222) (lf 1008923970986836054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 7453223270889304653832) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 83570937249816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 7896161326730020814902) (lf 1597507) (lf 1597507)) (node (lf 69825364451407) (lf 137998105485324) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 7969903243938975268876) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 7969759133148945661972) (lf 548883)) (node (lf 8117414157133615939724) (lf 954846690732048408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868503918561476612) (lf 100063612010550) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600517664) (lf 1130514566271811592) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 42334217805837) (lf 3457387) (lf 7453367395972985421850) (lf 42334217805837)) (node (lf 810742502000967812) (lf 10470015004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162629) (lf 14228062292) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 1130512368456482842) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 12080701492) (lf 7674755355251759988778) (lf 12013723795)) (node (lf 11879702699) (lf 11543560236) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369477) (lf 112158642569292) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007723) (lf 909831586588475454) (lf 1007723) (lf 1007723))) (node (node (lf 5972893719) (lf 9329115236) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220161190) (lf 954862083089530932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 1053965465221333082) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522835) (lf 5903624713299868942348) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597603) (lf 3342667) (lf 5903651740395191353366) (lf 1597603)) (node (lf 53328528793629) (lf 1008889886931681304) (lf 53328528793629) (lf 53328528793629)) (node (lf 1468229559387799623) (lf 983098) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9445746397715736690848) (lf 1130494775330652172) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 253969) (lf 3449251) (lf 7969786161343779700768) (lf 253969)) (node (lf 1351817) (lf 954848890963263516) (lf 1351817) (lf 1351817)) (node (lf 8707854107422429315212) (lf 1032282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 1130507970812559392) (lf 974965) (lf 974965))) (node (node (lf 117108257235091) (lf 1105978) (lf 7674728344649111994430) (lf 117108257235091)) (node (lf 167133284016144) (lf 954857687458938924) (lf 167133284016144) (lf 167133284016144)) (node (lf 9003002018649834406036) (lf 1008922871206723668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105589) (lf 1130525565817438282) (lf 2105589) (lf 2105589))) (node (node (lf 88520954912905) (lf 94568200896536) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 1008905281033994292) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 123153356193888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490077) (lf 7231799293808627335180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 6494019608349008805910) (lf 11074117765)) (node (lf 123156108116120) (lf 98966515908636) (lf 123156108116120) (lf 123156108116120)) (node (lf 1712325) (lf 8456454202) (lf 1712325) (lf 1712325)) (node (lf 107598678076771388835266596) (lf 1130488178797658132) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731789) (lf 3473791) (lf 7969759141945038684196) (lf 2214731789)) (node (lf 1417261) (lf 85769423978524) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 15704457322) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 1130496976098770982) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309074) (lf 1138778) (lf 1071975471321382974) (lf 7822230220957885309074)) (node (lf 3557187621) (lf 1053936877919043628) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881943) (lf 116555749572692) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 7969660047360073564168) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 7527091320773662916632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 12214648886) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832803997) (lf 8456634468) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268778629) (lf 3490145) (lf 7010483408616565243930) (lf 10268778629)) (node (lf 12013887651) (lf 85767947239452) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 117661435084876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 1130500273559961622) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 83572212760600) (lf 7969849215037097885734) (lf 11879587985)) (node (lf 97318390292621) (lf 11543199788) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 963882478497087564) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 1130514568553513002) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782161559) (lf 112159514902604) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1008923972329013334) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7969786148149640167432) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 10201284632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 954863183406465078) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 138001997799494) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 1071975467965939724) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7969849205141493235732) (lf 1138821)) (node (lf 2214846487) (lf 963853889181499416) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 100063612108854) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 1130525561388253192) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017453136398098442) (lf 3441009) (lf 8191264180520473935898) (lf 81000834017453136398098442)) (node (lf 161635054829607) (lf 918820092602056732) (lf 161635054829607) (lf 161635054829607)) (node (lf 130306155323595) (lf 14362116182) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 1130514567479771162) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 954862086377865268) (lf 8191327239711350259754) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 11543756844) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 112158642585676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 1130525565012131902) (lf 1007725) (lf 1007725))) (node (node (lf 48929945329673) (lf 128652189565034) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 954862085505450036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 7517012058) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 6493920523659648335884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 8191048005539336503318) (lf 1409359877)) (node (lf 53328528744465) (lf 83570937593880) (lf 53328528744465) (lf 53328528744465)) (node (lf 963883583311200390) (lf 112157702848570) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181475939) (lf 855760903269236748) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187979) (lf 3219847) (lf 8191210140623480274976) (lf 1187979)) (node (lf 58827831877675) (lf 963856090218020892) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 15033303136) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1130522264463933472) (lf 974899) (lf 974899))) (node (node (lf 86321931657349) (lf 123154631229498) (lf 7453376422963449479230) (lf 86321931657349)) (node (lf 1466419) (lf 8634040091381441675308) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 116556286345300) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 1130525566756962392) (lf 2007261) (lf 2007261))) (node (node (lf 972865490711134356) (lf 774702705502683160) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1548349) (lf 98964503199796) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 1053965465624068192) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 6272586616372495335436) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 7969786155846221561878) (lf 13221798021)) (node (lf 2617548835) (lf 810733702350274588) (lf 2617548835) (lf 2617548835)) (node (lf 1613961) (lf 7517012026) (lf 1613961) (lf 1613961)) (node (lf 1612353544697692230) (lf 1130496974890811412) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 3288473609) (lf 702645114081869848) (lf 7453340379872779288612) (lf 3288473609)) (node (lf 59926672416811) (lf 85770363519004) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 1032312) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1103492970520854566) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1138788) (lf 1071975472126689354) (lf 1237015)) (node (lf 3557072917) (lf 94566456541228) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 1053958869091172436) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 7969669054559328321544) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 819738701910687768) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1432213954964701214) (lf 12214845494) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 53332690034775) (lf 8053981286) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7674638245168773726220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1187977) (lf 3391845) (lf 7969732114849716273178) (lf 1187977)) (node (lf 55528357404707) (lf 85769960505372) (lf 55528357404707) (lf 55528357404707)) (node (lf 129206375243971) (lf 13691043916) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498218) (lf 1103492969447112726) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 819740903416971292) (lf 7674755353052736733222) (lf 1204243)) (node (lf 103915728511141) (lf 94564711350316) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 112157031874636) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 138004682588202) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026202252887867526) (lf 112159515148364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309015) (lf 12080431156) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 117655798054998) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 1071961174046130184) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 128653061865496) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 963870381855916086) (lf 14161584323) (lf 14161584323)) (node (lf 15034212558) (lf 1130485978969063432) (lf 15034212558) (lf 15034212558)) (node (lf 3227961) (lf 7969669061156398088212) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 7453205263087864905748) (lf 155653)) (node (lf 103914654638221) (lf 918817893578801176) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 1008906378532306998) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1130496974085505032) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 614411) (lf 3359079) (lf 7969759136447480545306) (lf 614411)) (node (lf 11611185315) (lf 10469720092) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 117661971955796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 138004682424342) (lf 7584194667) (lf 7584194667))) (node (node (lf 5570256915) (lf 85771236081692) (lf 7969786166841337839658) (lf 5570256915)) (node (lf 130303739076749) (lf 94566456180780) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 8634085144969901506636) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 1130517867491098672) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 123154631229530) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 7822338320538517733428) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 117656200724566) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 7674755336560062316552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3260743) (lf 7674755343157132083220) (lf 1335431)) (node (lf 6375596059) (lf 963853891597418520) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 14362001466) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 1130484879725854732) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835717) (lf 3424627) (lf 7453223284083444187168) (lf 112711552835717)) (node (lf 819750800901554310) (lf 7896161312436369653788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 14362329174) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344681134) (lf 138004682457114) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46732801155093) (lf 12214919222) (lf 7453376415266868084784) (lf 46732801155093)) (node (lf 16040583343) (lf 918828890037256236) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 112158642733132) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 892989) (lf 138004682801220) (lf 892989) (lf 892989))) (node (node (lf 5972893705) (lf 7526974227183351070744) (lf 5972893705) (lf 5972893705)) (node (lf 171527438237720) (lf 963869284357554228) (lf 171527438237720) (lf 171527438237720)) (node (lf 52233044189259) (lf 8456552538) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162395) (lf 7674512144379207122956) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 6272631657866327261206) (lf 4630618117)) (node (lf 10625756950164750401552) (lf 83570937692184) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564335815) (lf 116556286296122) (lf 14564335815) (lf 14564335815)) (node (lf 128658095751330) (lf 909804098797781004) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1695883) (lf 3473789) (lf 7969903254934091546656) (lf 1695883)) (node (lf 129204361732267) (lf 85770363420700) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 917604) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 1130512369127571492) (lf 811059) (lf 811059))) (node (node (lf 117110136316053) (lf 13691347020) (lf 7969903271426765963326) (lf 117110136316053)) (node (lf 12148170915) (lf 94566053789740) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1008922872280514644) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445858999802391134396) (lf 7231754255613330292744) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 17044376608787) (lf 810731499703140376) (lf 17044376608787) (lf 17044376608787)) (node (lf 4094074909) (lf 1053942375476838454) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7517028452) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 7453205258689818394636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3211615) (lf 1071961174985654294) (lf 1630343)) (node (lf 11208532131) (lf 819740900128636956) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 8456552506) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 59930564976683) (lf 1130525562193559572) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 9731940489) (lf 10201686040) (lf 7674755351953225105444) (lf 9731940489)) (node (lf 33538393350181) (lf 85770363666460) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396644407632502292496) (lf 954875278034370636) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991349) (lf 138004682555430) (lf 991349) (lf 991349))) (node (node (lf 10256632915856673923090) (lf 1138800) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 99517816152213) (lf 94566456688684) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 117654590013526) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 7453205256490795139080) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 954846689523875864) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564846) (lf 918834386387435574) (lf 1564846) (lf 1564846)) (node (lf 69825498701903) (lf 128651317149802) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 1071961174314565644) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3211583) (lf 7453232284685629177876) (lf 286731)) (node (lf 6936696433977169445004) (lf 954846689926742040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412128323) (lf 1008906380142968886) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332555800609) (lf 909801899371872264) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1663115) (lf 3359083) (lf 7969849208440028119066) (lf 1663115)) (node (lf 11611185285) (lf 128653330300956) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 14227914836) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 1130496975293464602) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 94567328940076) (lf 1071961176327831594) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 11543461932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 963886882651390098) (lf 1053954470105088076) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693419988264583256) (lf 1130511271360757822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48930482233367) (lf 123154631278688) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 918833286875807796) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987481624) (lf 117656200872022) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260687) (lf 8191327221019652587528) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3195211) (lf 7969930269934786052116) (lf 1597579)) (node (lf 86441664369572614550798358) (lf 83571340165144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687948871) (lf 835642) (lf 56630687948871) (lf 56630687948871)) (node (lf 8302034753247350751392) (lf 720652914447876108) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7453250305681208459296) (lf 7527046280383705464964)) (node (lf 1368201) (lf 954848889755303964) (lf 1368201) (lf 1368201)) (node (lf 8117504253868195217548) (lf 15704342618) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317723697232) (lf 1130500274231050272) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 83418980840614172431630340) (lf 100064886997046) (lf 1071967773800349744) (lf 83418980840614172431630340)) (node (lf 167129056116752) (lf 8634031084182186917932) (lf 167129056116752) (lf 167129056116752)) (node (lf 119311307415701) (lf 963886876006727764) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 138004682817606) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929289) (lf 702645112806801432) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115755) (lf 1008905279423381556) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961290) (lf 8456634458) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293467) (lf 6051207673089068548108) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 7453232285785140805654) (lf 10000343173)) (node (lf 123705863905425) (lf 774704904660156444) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564253833) (lf 6711623738) (lf 14564253833) (lf 14564253833)) (node (lf 13134604257418382426180) (lf 1130525561656688652) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 927837190414745734) (lf 3383707) (lf 1071978767843049504) (lf 927837190414745734)) (node (lf 1053937981860438154) (lf 1008892085954936860) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893198023) (lf 983142) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 936838890701586468) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 14362402902) (lf 8191291221909447508030) (lf 117110136283269)) (node (lf 819754100241744018) (lf 1008900882047959084) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511405016791359471638) (lf 116556286427220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902398014) (lf 5903624711100845686792) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738724379) (lf 8264952076524132401176) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 12214550582) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 128650914381924) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7969732107153134878732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 145136608681988) (lf 3342687) (lf 7969903249436533407766) (lf 145136608681988)) (node (lf 11476983971) (lf 10469457948) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 8456634426) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 1130493676490096662) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715081) (lf 83572212662296) (lf 7453277330577507614758) (lf 10805715081)) (node (lf 90673421238057828838834188) (lf 819749696892747820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206733) (lf 954875279644983372) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 909820591069544490) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044239291965458) (lf 1106046) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1098977826827436180) (lf 98962086772788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 1008923971121053782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 7453232278088559411208) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 112160387203096) (lf 51129237069837) (lf 51129237069837)) (node (lf 4765294659) (lf 954863182601158710) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 137999045009434) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 8191264172823892541452) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7453277320681902964756) (lf 548899)) (node (lf 8117414155484147122316) (lf 8634031073187070640152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940561512599404548) (lf 100063612026934) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944727638820388896) (lf 1130517864806744072) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 7969885237237047148570) (lf 80999653353768227677749252)) (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 14228111444) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 909811794976522266) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 12080021515) (lf 7969903260431649685546) (lf 14161207443)) (node (lf 11879702695) (lf 128654404042796) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 1053954470105104460) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 1130514569895690302) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 128652189450342) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161174) (lf 954862083894837300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 123152819290202) (lf 15101272279) (lf 15101272279)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7010456384819777716246) (lf 7158066364012550996100)) (node (lf 18143888220177) (lf 1008889887468552216) (lf 18143888220177) (lf 18143888220177)) (node (lf 13893165251) (lf 1032250) (lf 13893165251) (lf 13893165251)) (node (lf 9445746396616225063072) (lf 1130496974353940492) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647185) (lf 3473785) (lf 7453340377673756033056) (lf 647185)) (node (lf 1450121) (lf 954848891365916700) (lf 1450121) (lf 1450121)) (node (lf 8707854109071898083468) (lf 15033204832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007735) (lf 1130512368859136032) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626131) (lf 1138746) (lf 7969876249829001691198) (lf 99516339626131)) (node (lf 11879702701) (lf 963864884297777196) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 116554944168020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105581) (lf 138004682850378) (lf 2105581) (lf 2105581))) (node (node (lf 119307817394325) (lf 7822194189957278826520) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665770) (lf 98964100382772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 123153758847072) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 7453160222693544607756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 7453250300183650320406) (lf 13221601413)) (node (lf 123156108116112) (lf 7822230220953321111580) (lf 123156108116112) (lf 123156108116112)) (node (lf 14027366537) (lf 123152819290170) (lf 14027366537) (lf 14027366537)) (node (lf 13134604257418382180388) (lf 1130491477332590612) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 3288473613) (lf 3506559) (lf 7010555471708161441828) (lf 3288473613)) (node (lf 26941055131685) (lf 85769960849436) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 15704506474) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1130500274633703462) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 15033491552) (lf 1071978769856315454) (lf 7822230218758660702340)) (node (lf 3557187605) (lf 94566053871660) (lf 3557187605) (lf 3557187605)) (node (lf 119311441649815) (lf 116556286443604) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 5903633718300100444168) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 7822239225953552613400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 128655075131446) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 8456700004) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 7969759128750899150860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122437) (lf 3514795) (lf 7453205266386399789082) (lf 1122437)) (node (lf 15235113123) (lf 1008892084880883740) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 13690945612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1130507970141470742) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 83572212826136) (lf 1071961176059396134) (lf 14027071633)) (node (lf 103915460059301) (lf 918828887084318764) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 963882478899740748) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1130517867088445482) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 1008918476045942860) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309043) (lf 12080332852) (lf 4228309043) (lf 4228309043)) (node (lf 53332287348821) (lf 1008923972731666518) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 7453340364479616499720) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 123155503644696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97322144410151951708749891) (lf 954863184077553718) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025162959) (lf 16846274677) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 5903633724897170210836) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8191210134026410508308) (lf 1204357)) (node (lf 4228128799) (lf 8265105198911463276568) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 100064014762038) (lf 14295867589) (lf 14295867589)) (node (lf 141302345490641) (lf 138004682309640) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479126669) (lf 3457393) (lf 1071967772323954714) (lf 112710479126669)) (node (lf 1324114369164140578) (lf 918820092736274460) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912724082829) (lf 14362132566) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1130517866014703642) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 98965375369268) (lf 7453340386469849055280) (lf 1220629)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 1053954470507790412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007709) (lf 130854635348030) (lf 1007709) (lf 1007709))) (node (node (lf 5972893717) (lf 9329115248) (lf 5972893717) (lf 5972893717)) (node (lf 3691421721) (lf 963869282344288308) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 8053882970) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 7010483406417541988374) (lf 2483101701)) (node (lf 10625473221738958618640) (lf 83571340247064) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027382981) (lf 112158239719482) (lf 14027382981) (lf 14027382981)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187975) (lf 3375485) (lf 1071961175656742944) (lf 1187975)) (node (lf 10994520700901422022666) (lf 85768618590236) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6376005711) (lf 15033368672) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 1130525562998865952) (lf 1007715) (lf 1007715))) (node (node (lf 99516339658901) (lf 128652189450298) (lf 7969885257028256448574) (lf 99516339658901)) (node (lf 3691421747) (lf 963864886311043116) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 116556688998484) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007229) (lf 138004682965080) (lf 2007229) (lf 2007229))) (node (node (lf 972861642219094152) (lf 8633850929201975492632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124085) (lf 12214288438) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 1053965466160939104) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 7010456379322219577356) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 7305766419586253045782) (lf 7231862348606289805445)) (node (lf 2885984291) (lf 810733702887145500) (lf 2885984291) (lf 2885984291)) (node (lf 1777873) (lf 8053882938) (lf 1777873) (lf 1777873)) (node (lf 1612353544697692198) (lf 1130500273425743892) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 5435957257) (lf 810731504870522904) (lf 7969849213937586257956) (lf 5435957257)) (node (lf 33538124898341) (lf 1053928082228723740) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 7896161338824648720460) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1130514568285077542) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 1106022) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538661720085) (lf 1053936878321745964) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 116556286525524) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 8191029983444245594120) (lf 3252619) (lf 3252619))) (node (node (lf 10470252682) (lf 819738702581776408) (lf 10470252682) (lf 10470252682)) (node (lf 1432213954964668446) (lf 7896125297933001785398) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 53332690034767) (lf 8456634470) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 7969786150348663422988) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1253513) (lf 3424613) (lf 7010510430214329516058) (lf 1253513)) (node (lf 55528894341157) (lf 85770363158556) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509461699) (lf 128656551526476) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234301610) (lf 1130514567211335702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 10470121500) (lf 7969903258232626429990) (lf 1543675923)) (node (lf 97318390243469) (lf 94564845568044) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 112157702963276) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 1130507971886301232) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386017198214) (lf 116557561413716) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3691307031) (lf 128654940913716) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 117656200708182) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 10201464856) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 8265105215404137693238) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340878) (lf 1130488177992351752) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277113) (lf 7010456383720266088468) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7969714097152671875092) (lf 286725)) (node (lf 121506840682637) (lf 918817894384107544) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 100062269751350) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 1130500272620437512) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 3408231) (lf 7453277323980437848090) (lf 1155211)) (node (lf 12148056227) (lf 123155772080156) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 14227816532) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 1130491477735243802) (lf 7315742821) (lf 7315742821))) (node (node (lf 82814444134824463330082835) (lf 85771236130844) (lf 7453340383171314171946) (lf 82814444134824463330082835)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1008918474234003532) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 1130522265537675312) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 9328967770) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 7896125296833490157620) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 1053959968065929302) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 7969903241739952013320) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3293511) (lf 7969903248337021779988) (lf 1597575)) (node (lf 4228112407) (lf 1008889885857890328) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 737338) (lf 1630279) (lf 1630279)) (node (lf 141302345441441) (lf 1130485979237498892) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 112711552966797) (lf 3473779) (lf 7969732118148251156512) (lf 112711552966797)) (node (lf 11208532105) (lf 954848888949997596) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323533) (lf 15033172058) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344681134) (lf 1130493677161185312) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46732801187861) (lf 12214255627) (lf 7674755358550294872112) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 7896161321232462676012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 8265105231896812109908) (lf 119311307530389) (lf 119311307530389)) (node (lf 761917) (lf 1130514570432561222) (lf 761917) (lf 761917))) (node (node (lf 88520954929301) (lf 7822122132363240767512) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638710399019) (lf 963869284760207412) (lf 34638710399019) (lf 34638710399019)) (node (lf 52233044189211) (lf 128650377511002) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195163) (lf 7969660049559096819724) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 6493992586751244533782) (lf 2483200005)) (node (lf 88521223381137) (lf 83571340410904) (lf 88521223381137) (lf 88521223381137)) (node (lf 1712327) (lf 117653784674362) (lf 1712327) (lf 1712327)) (node (lf 59930162520133) (lf 1130514566540247052) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1433735) (lf 3506557) (lf 8191264183819008819232) (lf 1433735)) (node (lf 129204227498147) (lf 1008892085149630492) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 983140) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 909817292534661156) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 14228185172) (lf 8191264200311683235902) (lf 99516339626117)) (node (lf 12148170899) (lf 94566456442924) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 1008922872817385556) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975096895) (lf 7453115184498247565320) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 112162400469046) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 8053899364) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 7969714092754625363980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3244383) (lf 7453367393773962166294) (lf 1122313)) (node (lf 11476967587) (lf 819740900799725596) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 128650377510970) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 138004682407956) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715085) (lf 954846692946640920) (lf 7969903257133114802212) (lf 10805715085)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 8634031101774372962380) (lf 14027448525) (lf 14027448525)) (node (lf 958565) (lf 1130500274902138922) (lf 958565) (lf 958565))) (node (node (lf 10256777031044749778962) (lf 1106040) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 117655261102166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 7969714090555602108424) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 83568923983896) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819284142) (lf 918834387058524214) (lf 12819284142) (lf 12819284142)) (node (lf 52232909938767) (lf 8456700016) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211569) (lf 7453376395475658784780) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 7969741118750436147220) (lf 548875)) (node (lf 8117288054694580748428) (lf 8265096191712208519192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042021443) (lf 100062404050998) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 1103492968507588616) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 3391851) (lf 8191210137324945391642) (lf 1155085)) (node (lf 12148056197) (lf 10469900316) (lf 12148056197) (lf 12148056197)) (node (lf 59928551710733) (lf 128657088397396) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 1130500273828397082) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 1053936880133685292) (lf 7453367404769078444074) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 112157703045196) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1130512370872401982) (lf 2056315) (lf 2056315))) (node (node (lf 1677910025) (lf 123154631426144) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 918833287546896436) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 123152013983834) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3244363) (lf 8191327227616722354196) (lf 1335443)) (node (lf 1318945) (lf 1008889886126374936) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849154) (lf 15704342586) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9445746397716005191840) (lf 1130491476795719692) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 7969759139746015428640) (lf 7527046286980976582794)) (node (lf 11879620745) (lf 8634031075386093895708) (lf 11879620745) (lf 11879620745)) (node (lf 8707800064226900869260) (lf 917594) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317723697200) (lf 855771897982861344) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 86321931657363) (lf 1008906381418037302) (lf 8191327243009885143088) (lf 86321931657363)) (node (lf 167133284016172) (lf 954857686519414828) (lf 167133284016172) (lf 167133284016172)) (node (lf 121510330671253) (lf 963886876543598676) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 1130517869235929162) (lf 2056413) (lf 2056413))) (node (node (lf 119307817394327) (lf 6715389545532692463640) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576115739) (lf 1008905280094470196) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 8456699994) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 6272568601973985820684) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 7969741119849947774998) (lf 11074084997)) (node (lf 88521156264080) (lf 774704905331245084) (lf 88521156264080) (lf 88521156264080)) (node (lf 1630345) (lf 6845841466) (lf 1630345) (lf 1630345)) (node (lf 13134604257418382426148) (lf 138004682342412) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1187857) (lf 3408255) (lf 7453232293481722200100) (lf 1187857)) (node (lf 1053936882281627786) (lf 1008892086491807772) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972619) (lf 1032294) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1130525563267301412) (lf 2007251) (lf 2007251))) (node (node (lf 6641530511650192507012) (lf 14362001419) (lf 1071971073274806334) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1008900882584829996) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 116556689080404) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884831944766) (lf 7010429355525432049672) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 32437673615379) (lf 810731503863889944) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915929829532) (lf 123157516910646) (lf 103915929829532) (lf 103915929829532)) (node (lf 15101304989) (lf 128651317035108) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 7453232280287582666764) (lf 3227943) (lf 3227943)))) (node (node (node (lf 145137145552900) (lf 3408225) (lf 1071967772055519254) (lf 145137145552900)) (node (lf 12013854883) (lf 918820090991296540) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8456699962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 1130494776001740822) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456905) (lf 83572212678680) (lf 7305766428382346068006) (lf 11879456905)) (node (lf 97318390292645) (lf 8633895976193365557292) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 963882476483821644) (lf 14027432081) (lf 14027432081)) (node (lf 2007221) (lf 1103492970789290026) (lf 2007221) (lf 2007221))) (node (node (lf 100615582834835) (lf 1138814) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 112162266251316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 8634085150467459645526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 7453250292487068925960) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 116558433779736) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 8265096208204882935862) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 137999447662624) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 1071967771384430604) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 9518817198302440800260) (lf 3547567) (lf 7969786154746709934100) (lf 9518817198302440800260)) (node (lf 8117414157133615890572) (lf 954846691403137048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13758931139) (lf 100064014680118) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212113) (lf 1103500665089097736) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 7674755346455666966554) (lf 81000833945388945089052676)) (node (lf 161631833481250) (lf 918820091930968092) (lf 161631833481250) (lf 161631833481250)) (node (lf 100344827939109294114947084) (lf 14362034262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1103492969715548186) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 12080734260) (lf 8191264189316566958122) (lf 12013756563)) (node (lf 12819243183) (lf 11543642156) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076869) (lf 112157703061580) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007675) (lf 1130517868430622782) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 9329049702) (lf 2214797333) (lf 2214797333)) (node (lf 1107986125593821334) (lf 954862084565925940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509721) (lf 123153356161114) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3457357) (lf 7453178242589612261398) (lf 1089541)) (node (lf 53328528777241) (lf 1008889887871205400) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430036163) (lf 112156226453562) (lf 14430036163) (lf 14430036163)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3506553) (lf 7674701306558673305632) (lf 647199)) (node (lf 96768164659336) (lf 8265105201110486532124) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 15033221216) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 1130514567882424352) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 9060433978) (lf 8191237178713918963774) (lf 117108525670547)) (node (lf 11879686289) (lf 8265105209906579554348) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 116555078385748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105565) (lf 1130525566220091472) (lf 2105565) (lf 2105565))) (node (node (lf 720660063086346376) (lf 774702704831594520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665754) (lf 98964100399156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 123153356210272) (lf 6510321755) (lf 6510321755)) (node (lf 3490079) (lf 7674521151578461880332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 7969759134248457289750) (lf 11074183301)) (node (lf 123156108083344) (lf 810733700873879580) (lf 123156108083344) (lf 123156108083344)) (node (lf 1777861) (lf 123153356161082) (lf 1777861) (lf 1777861)) (node (lf 56631493189671) (lf 1130493676355878932) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957261) (lf 3539327) (lf 7453277329477995986980) (lf 5435957261)) (node (lf 33538393350187) (lf 85770363502620) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 983152) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 15033524320) (lf 1071967775276744774) (lf 7822230220957683957892)) (node (lf 4094074917) (lf 94566456524844) (lf 4094074917) (lf 4094074917)) (node (lf 135804250415255) (lf 116556689096788) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 7010438362724686807048) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 7896026202248525037592) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705567) (lf 12214730806) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008927826794610844) (lf 128650914381926) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162411) (lf 7010555458514021908492) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268844169) (lf 3539297) (lf 7969714100451206758426) (lf 10268844169)) (node (lf 8338730055520019054755) (lf 85768752545820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 123158993305676) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 1130512368188047382) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 83572212875288) (lf 7453367402570055188518) (lf 14027202705)) (node (lf 95119232770189) (lf 963864884029112364) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1008918473160212556) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1130522265135022122) (lf 8121147479) (lf 8121147479))) (node (node (lf 819738705199775878) (lf 112159514984524) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691405351) (lf 123157382692916) (lf 3691405351) (lf 3691405351)) (node (lf 66526426882133) (lf 117654590095446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 7969849198544423469064) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 10201366552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277955) (lf 954863184614424630) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340878) (lf 1130480481410842632) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178809) (lf 7010438369321756573716) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1071961174851436564) (lf 1335429)) (node (lf 6375612447) (lf 963853889852588056) (lf 6375612447) (lf 6375612447)) (node (lf 13758931077) (lf 100064014827574) (lf 13758931077) (lf 13758931077)) (node (lf 123710025113761) (lf 666609718516678668) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 3482023) (lf 7969930273233320935450) (lf 112711552868493)) (node (lf 11745419427) (lf 918820093407363100) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 128657222615126) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307833036972) (lf 972862189759823898) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 15944596496403) (lf 1008905281906409524) (lf 7969849220534656024624) (lf 15944596496403)) (node (lf 16040452267) (lf 8265060173910305767468) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 1053954471044661324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007677) (lf 138004682752062) (lf 1007677) (lf 1007677))) (node (node (lf 2214797321) (lf 6346382606463792283672) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 8265105214304626065460) (lf 8120623157) (lf 8120623157)) (node (lf 14564368537) (lf 8456536154) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7453205264187376533526) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 83570937610264) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564253893) (lf 112158642372666) (lf 14564253893) (lf 14564253893)) (node (lf 6913024067) (lf 882782501033508876) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3391869) (lf 7969876233336327274528) (lf 1433745)) (node (lf 10994736873683535806474) (lf 1053928081825939484) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214727) (lf 15033417824) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 138004682506272) (lf 1007699) (lf 1007699))) (node (node (lf 117108525703317) (lf 9329115194) (lf 8191246185913173721150) (lf 117108525703317)) (node (lf 3959857203) (lf 963864886713696300) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 1008922871475208276) (lf 48934106587207) (lf 48934106587207)) (node (lf 1941725) (lf 130856782831710) (lf 1941725) (lf 1941725))) (node (node (lf 972865490711134344) (lf 774702706307989528) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124077) (lf 918834384642457654) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 123153356292192) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 7453178237092054122508) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3490139) (lf 7453340372176197894166) (lf 1122439)) (node (lf 2886000675) (lf 810733703289798684) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 8456536122) (lf 14564335753) (lf 14564335753)) (node (lf 1925227) (lf 1130507970007253012) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 819738704125280280) (lf 1071961175925178404) (lf 3288604689)) (node (lf 24741897609229) (lf 1053928082765594652) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 954875277229064268) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 1130517866820010022) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1138790) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 1053936878858616876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 116556689178708) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 7453178234893030866952) (lf 3260675) (lf 3260675))) (node (node (lf 85772310036618) (lf 819738703118647320) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732696719070832541726) (lf 918834385582129206) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701915) (lf 8456700006) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106507) (lf 3457381) (lf 7453232287984164061210) (lf 106507)) (node (lf 10773132750418740527108) (lf 112160655638556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927853687049044106) (lf 13691125836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224435015574619766954) (lf 1130517865746268182) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812111379) (lf 954848891969896476) (lf 8191264187117543702566) (lf 1812111379)) (node (lf 103915728511117) (lf 1053936877918699564) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 112158239834188) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 1130512369932877872) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870385950048390) (lf 116557561495636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7986405415) (lf 12080513076) (lf 7986405415) (lf 7986405415)) (node (lf 66526426882073) (lf 1053959967663243350) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 10201530392) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 963870382527004726) (lf 13624729795) (lf 13624729795)) (node (lf 14967029966) (lf 1130491476527284232) (lf 14967029966) (lf 14967029966)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 7453223277486374420500) (lf 548869)) (node (lf 103914386137229) (lf 918817894920978456) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1008906378800791606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1130507969201946632) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1269899) (lf 3424615) (lf 7969786158045244817434) (lf 1269899)) (node (lf 99517413499043) (lf 10469802012) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1130493676758532122) (lf 7315742797) (lf 7315742797))) (node (node (lf 10134659219) (lf 11543863340) (lf 7969849217236121141290) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 116559775957036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 1008918474770874444) (lf 14430134467) (lf 14430134467)) (node (lf 16577642678) (lf 1130525564072607792) (lf 16577642678) (lf 16577642678))) (node (node (lf 18143619768329) (lf 9329115226) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 918833286070501428) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495457816) (lf 117655798153302) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3211535) (lf 8191264170624869285896) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8191264177221939052564) (lf 1204363)) (node (lf 6375596055) (lf 83569595334680) (lf 6375596055) (lf 6375596055)) (node (lf 47834057990211) (lf 15033172026) (lf 47834057990211) (lf 47834057990211)) (node (lf 141302345375905) (lf 1130488178260787212) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 6346382602072256233604) (lf 3539315) (lf 7453232291282698944544) (lf 6346382602072256233604)) (node (lf 1368229) (lf 8265096193911231774748) (lf 1368229) (lf 1368229)) (node (lf 121509793800333) (lf 819290) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040706222) (lf 1130494776672829472) (lf 16040706222) (lf 16040706222))) (node (node (lf 83417800140907063963435012) (lf 12214951990) (lf 7969903263730184568880) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 8265096202707324796972) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 963886875201421396) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020074998952721350716) (lf 1130517868967493702) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399003) (lf 1008905279020679220) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905995) (lf 128650914381914) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 8191020978444014092300) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 7453223278585886048278) (lf 4630814725)) (node (lf 123705863938201) (lf 94568469331996) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027382921) (lf 117655797940282) (lf 14027382921) (lf 14027382921)) (node (lf 59930162520101) (lf 1130517865075179532) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1695879) (lf 3539325) (lf 1071967772726607904) (lf 1695879)) (node (lf 129204361715875) (lf 1008892085283848220) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 1032292) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 909817292937314340) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670533) (lf 14227767307) (lf 1071967774739873854) (lf 117108525670533)) (node (lf 12282388643) (lf 1008900881242652716) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1008922873220038740) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832141406) (lf 7674476113383164837896) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 32437539397651) (lf 7822230218754297856024) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685058221) (lf 116560447045686) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 8456552548) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 7010501415318493364236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188963496839159812) (lf 3277151) (lf 7674728322658879438870) (lf 1188963496839159812)) (node (lf 12013838499) (lf 819740901605031964) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 128650914381882) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992207901063921738) (lf 1130488178931875862) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 11879456909) (lf 83572212580376) (lf 8191327236412815376420) (lf 11879456909)) (node (lf 33538393350157) (lf 100067101294636) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573325) (lf 954875278705459276) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 1130507971483648042) (lf 958549) (lf 958549))) (node (node (lf 10256777044238889312274) (lf 983051) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1098981675319574692) (lf 12080070708) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8191327264458147414166) (lf 117655797973078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 8191075019440519381000) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477275) (lf 83569595072536) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819284142) (lf 918834387595395126) (lf 12819284142) (lf 12819284142)) (node (lf 69825364451415) (lf 137997837049864) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 7674755338759085572108) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 7453250299084138692628) (lf 286739)) (node (lf 8117414157133615939732) (lf 954846690597830680) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 1053942375477182518) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 909801899774525448) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740152582149) (lf 3441003) (lf 1071961175254089754) (lf 24740152582149)) (node (lf 99517413499013) (lf 10469965852) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132727140421) (lf 14227996756) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194605) (lf 1130507970409906202) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 94567329103916) (lf 7453376411968333201450) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 11543543852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133264076883) (lf 112158239916108) (lf 51133264076883) (lf 51133264076883)) (node (lf 1040507) (lf 909831586185822270) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346057) (lf 9329049700) (lf 48929945346057) (lf 48929945346057)) (node (lf 855784546461073558) (lf 918833288083767348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 123152148201562) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1071975468502810644) (lf 1597587)) (node (lf 18144022470681) (lf 1008889886260592664) (lf 18144022470681) (lf 18144022470681)) (node (lf 1468229558850871362) (lf 917562) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9445746397716005126304) (lf 738667312957390860) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7453277327278972731424) (lf 7527046286980775231620)) (node (lf 1450149) (lf 954848890426392604) (lf 1450149) (lf 1450149)) (node (lf 8707854109071898132620) (lf 983130) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527724592) (lf 855771898385514528) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 99516071190675) (lf 1053942377691824182) (lf 7453367415764194721854) (lf 99516071190675)) (node (lf 1369155862660481040) (lf 954857687056285740) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406084) (lf 963886876946251860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 1130522267282505802) (lf 2056381) (lf 2056381))) (node (node (lf 119307280507017) (lf 774702702684110872) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 1008905280631341108) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 123152819322976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440925) (lf 6493929530858903093260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 1071947980845924374) (lf 10000375941)) (node (lf 1008894837687255184) (lf 774704905868115996) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14564335813) (lf 128649974726714) (lf 14564335813) (lf 14564335813)) (node (lf 13134604253569890156580) (lf 1130485979774369812) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1140957193) (lf 3441023) (lf 7453250307880231714852) (lf 1140957193)) (node (lf 1053937981793255562) (lf 1008892086894460956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 15704391786) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 138004682539044) (lf 2056439) (lf 2056439))) (node (node (lf 7822122132367603810436) (lf 14362435670) (lf 8191327250706466537534) (lf 7822122132367603810436)) (node (lf 4094074931) (lf 1008900882987483180) (lf 4094074931) (lf 4094074931)) (node (lf 122610110881991) (lf 1053958868151615572) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105568) (lf 7453151213295266594824) (lf 2105568) (lf 2105568))) (node (node (lf 50031738740763) (lf 100065759117336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 12214632502) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 8053981284) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 7969741114352389636108) (lf 3260711) (lf 3260711)))) (node (node (node (lf 145137145610249) (lf 3440993) (lf 8191327228716233981974) (lf 145137145610249)) (node (lf 15235080355) (lf 954848888547131420) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 116561923440716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 1130496975025029142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940553) (lf 1053925885017407512) (lf 7453340380972290916390) (lf 14026940553)) (node (lf 103915728511147) (lf 819749698234925100) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206673) (lf 963882477154910284) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 909820591472197674) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 954875280517398604) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098981675319459988) (lf 116560312827956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 1008923971792142422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 7453277314084833198088) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 117657945423896) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570601027) (lf 954863183272247350) (lf 5570601027) (lf 5570601027)) (node (lf 69825364418591) (lf 138000521404464) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473717) (lf 8191327223218675843084) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3457347) (lf 7453340371076686266388) (lf 1106053)) (node (lf 2214846491) (lf 954846691940007960) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1053942376416755766) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179345) (lf 1130522262853320712) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 7969903251635556663322) (lf 81000834017446539126980612)) (node (lf 161635054706722) (lf 8265060165114212745244) (lf 161635054706722) (lf 161635054706722)) (node (lf 100344827939109294114897932) (lf 123159664394326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726093) (lf 909811795379175450) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 954862086109429812) (lf 1071967773397696554) (lf 14161240211)) (node (lf 16040468655) (lf 11543707692) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076821) (lf 112158239932492) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056427) (lf 999903578733396030) (lf 2056427) (lf 2056427))) (node (node (lf 1677893641) (lf 9329164390) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220062870) (lf 954862085102796852) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384921) (lf 123153758814298) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 6272559594774731063308) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3490125) (lf 7969687076654419230742) (lf 872488965)) (node (lf 53328528777233) (lf 83570400722968) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430101703) (lf 1008918473160097850) (lf 14430101703) (lf 14430101703)) (node (lf 6913040483) (lf 855760902866583564) (lf 6913040483) (lf 6913040483))) (node (node (lf 1216014782356914186) (lf 3187075) (lf 7969849211738563002400) (lf 1216014782356914186)) (node (lf 1400875) (lf 8634040082585348653084) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 128657893703776) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1130517866417356832) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 9328869434) (lf 1071964476204941374) (lf 117110136283283)) (node (lf 97318457409680) (lf 963864884968865836) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834291348) (lf 116555749474388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105533) (lf 138004682899536) (lf 2105533) (lf 2105533))) (node (node (lf 7969714099905612644488) (lf 8264916047727113371672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178115550791936065562) (lf 98964100481076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869909) (lf 123153758863456) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 7969669056758351577100) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7453277321781414592534) (lf 13221666949)) (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 123153758814266) (lf 14564237449) (lf 14564237449)) (node (lf 65427854647335) (lf 1130494775867523092) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731785) (lf 702645113813434392) (lf 7969786163542802956324) (lf 2214731785)) (node (lf 26941055131661) (lf 85769960865820) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1032304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309060) (lf 1106020) (lf 8191327257303536304202) (lf 7822230220957885309060)) (node (lf 4094074901) (lf 94566053888044) (lf 4094074901) (lf 4094074901)) (node (lf 122609976631495) (lf 1053958868554301524) (lf 122609976631495) (lf 122609976631495)) (node (lf 3219847) (lf 7453160220494521352200) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957988797898440714) (lf 819738701776470040) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1432179320012849182) (lf 12214796342) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1826911) (lf 128651317035110) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7453277316283856453644) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10268844169) (lf 3375461) (lf 7453223280784909303834) (lf 10268844169)) (node (lf 1351717) (lf 85769423634460) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 13691027532) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234498250) (lf 909809595953266710) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7674638256168252833928) (lf 810733703893778460) (lf 7453376409769309945894) (lf 7674638256168252833928)) (node (lf 103915460059277) (lf 94564040261676) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 112156897656908) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447))) (node (node (lf 963853893275631750) (lf 112159515000908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309031) (lf 12080414772) (lf 4228309031) (lf 4228309031)) (node (lf 48934106603545) (lf 117655261184086) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 8191210127429340741640) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 10201382936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624713411) (lf 954863185017077814) (lf 13624713411) (lf 13624713411)) (node (lf 15034212566) (lf 1130484879457419272) (lf 15034212566) (lf 15034212566)) (node (lf 3211577) (lf 7453160227091591118868) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 7969876226739257507860) (lf 1597573)) (node (lf 2080595991) (lf 963853889986805784) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 13690830906) (lf 14295801989) (lf 14295801989)) (node (lf 123709890961569) (lf 1103463281961631756) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 95118293049477) (lf 3359091) (lf 8191327230915257237530) (lf 95118293049477)) (node (lf 12282290339) (lf 918820093944234012) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871693) (lf 14362214486) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935630) (lf 972862190162477082) (lf 16040935630) (lf 16040935630))) (node (node (lf 29139004497941) (lf 98965375467572) (lf 1071961176730484784) (lf 29139004497941)) (node (lf 12819226791) (lf 918828888695078956) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 112158240014412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958525) (lf 1130512371275055172) (lf 958525) (lf 958525))) (node (node (lf 48930482233353) (lf 702645108646051864) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120623129) (lf 963869283149594676) (lf 8120623129) (lf 8120623129)) (node (lf 15101272217) (lf 128649974825050) (lf 15101272217) (lf 15101272217)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7969714098252183502870) (lf 1409392645)) (node (lf 10625756950164884652048) (lf 83571340263448) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630405) (lf 116554273030202) (lf 1630405) (lf 1630405)) (node (lf 15772442819) (lf 1130512367516958732) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695889) (lf 3416479) (lf 7453376406470775062560) (lf 1695889)) (node (lf 10994736881380184383498) (lf 85769423896604) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6375989323) (lf 835684) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 1130500274499485732) (lf 1007667) (lf 1007667))) (node (node (lf 99516071190661) (lf 9329164346) (lf 1071965575716585534) (lf 99516071190661)) (node (lf 3959873587) (lf 94564711612460) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1008922871609426004) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 138004683014238) (lf 1941693) (lf 1941693))) (node (node (lf 972865490711117960) (lf 774702706844860440) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124061) (lf 963870381587251254) (lf 4094124061) (lf 4094124061)) (node (lf 6510321741) (lf 123153758945376) (lf 6510321741) (lf 6510321741)) (node (lf 3293473) (lf 7969687071156861091852) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1237127) (lf 3539291) (lf 7969849206241004863510) (lf 1237127)) (node (lf 3422871587) (lf 100066027552796) (lf 3422871587) (lf 3422871587)) (node (lf 1712265) (lf 7517028410) (lf 1712265) (lf 1712265)) (node (lf 59930565173323) (lf 1103492969312894996) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 5436088337) (lf 819738704393715736) (lf 7453367401470543560740) (lf 5436088337)) (node (lf 33538124898317) (lf 85769960947740) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 8265096220299510841420) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 1130522264866586662) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 15704612970) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996995749) (lf 94566053969964) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 116556689244244) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 7969687068957837836296) (lf 3285391) (lf 3285391))) (node (node (lf 10403070090) (lf 819738703521300504) (lf 10403070090) (lf 10403070090)) (node (lf 12819284142) (lf 8265060179407863906358) (lf 12819284142) (lf 12819284142)) (node (lf 53332690034719) (lf 128650914431082) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326251) (lf 7969849200743446724620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 221195) (lf 3506533) (lf 7969741122048971030554) (lf 221195)) (node (lf 10773348923200854310916) (lf 116558702215196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576194228362) (lf 13691191372) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9224444022773874507946) (lf 1130522263792844822) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812127763) (lf 85771235934236) (lf 1071967773129261094) (lf 1812127763)) (node (lf 130304007577741) (lf 94565516656684) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 112158642487372) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 1103492971191943216) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 116557561512020) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 12080578612) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 117655261200470) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 10201579544) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 963870383869182006) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 7969687075554907602964) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p40388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c28c2c8b70f91207645c87a4865b075c916872f0e561c5c185830f01120c6c1964757861e0cb613282ce83af47cc77c832d23d248b478482d71c9a03948f98ef923d248b4784832d05ae393404282d31d9e014405381ff1cca07ec751875703c2075a3abc19b032e3cec2308e1a83af0cb48f98ef923d248b478482d71c9a02141698ecf00a2029c0ff8e650156020407e922b03ae3a0c10f922702c61e643cd87570eb61e943c481d3016e1d7c8ee8f331e7e12dc8ff41d7a4561b6439786cb065a47cc77c91e9245a3c2416b8e4d010a0b4c7678051014e07fc1b480ab01021cb439581d70ebe3ccc2d48f3f22fa3cdc25491850a7220742af8f2a903b12dc1f8842d103a1d4c3b8806f08b2386a8c2d2090bf91d7e2428717235a127424d8f2b1e463cdc25c83eb0ebe3cfc26685f90bfa17fc29c9184a3d722dc40e475f8972088c05b87850f121d4c3ad88391042138c2ec842c83af3c2416b8e4d03fe399407e808505a63b3c02880810e2e075c79991ad09363cac79b84b90ebe3cfc1119232905f22e43c3475f8e2e1334241847180620a420ebcf0905ae39340ff8e6501fa121404280810e2e488c79b84b7246647ac79f8471105e1d7c3d481d7057232aa238c08108e211b415c83f113ca3cac12391a4a467074c918c7a50eae48be3c380b6a44712148be84a11e7e3c8c8ee8223244548ae915922d862a0f8a915cf0901c2036479b845f1c35489e1b8837b07ce0c7c771522387da074c23687a9112620ba8fcc08101ba489a8f4cebd23d248ac0f0921f1d460f8c05e91e0a3d347cc77c83e124460e1c771825d06e23af48fc91d9010205fc0ca81a11cca3cec08381770aa23cfc8ee91d523d22bd605b8af50f1948ae8ea91f31df20f8491183871dc609741b88ebd23f247a4914c29504761f2445b87b6a44f08ec05b9225a3ca1eda8f4cebd23b2034406b80df01ba393470d8f371e120214024831523d1488e1f086d90d9e481a910c31f07c5487e04381daa3c347840f280851c99476636c86cf00be01841ca91d8a43b041c0ba521b8eb61dd40375219852a485e3ce88930f9d48560b1806724271e5c908c8b70ee1482e45c8794865b2c2c1968b18a3fb232c44f51f38e2e02248fe51e98196139405545a5893611fa196c5a523e62c3c38b83e107c60dc41c380c101920c5418d8ee323d23c2477c825d052a3a8c04087c90f961f343a987570eb61f8c3eb8789057a1a141968f3f23ba16a405b8f3301c2034c23f8f3709363932196c5d71622478c19686f9112916968f98e830b4a3cfc1f180c9063617f477c85392416483e07c80ff239d47fe8be8f36a32f022c8cb45a59d0647cc2f385a50b523a8c04381df23fe03e49058ef8a41b0d64022827ca4170f841f18371063e05ac7718b398f3e097457ac2950edf1d8c3e845a58bce175c5878df30e2e1c3436b86cf1e66022c8d691ff0ade3be457a8b390c721a14333888b0ede22ec2d28ea303be00bc241920981920f8a2d2c6850b4a0ea4393520787c6481618f8394a4072334446c8bf111948063e880b70ec61e328ffc71723fb0c6c16551fba2fa3cfa8f9d1f307c547e610b82191d463a0c8fbc08723d147d612e8294a3e702c418f831506363b8c7848ef904ba47c61f08371052a47be3e491ed8ea61f8c19551eb844e088c7418ea323d3043c0ef51e7865602dc3f191e5916e1e128f1c71701c20cac3f187530f0a02dc25b84b923b547860f081e303ca399472691df809e029a8eec717098212fc8edcf2b235a3cca8ecc0c507cd475e05e83e691371ab43b5c76b1135475605e83e2a3a71bc43a491d1a2ca1c2a8e7cea3239b021c0ef51cb89a217f28e4c32307c5471e375841b0b9e14ba8e2c26d04de1b823b6c76d1169470e0b88394a383072c0f851bf8de246ca8dec3c9027646ee376834106d146e61338032a36f1bf43a551b58dd614042c885d1027a14c28d9c70f0e95228e45186c68f5f1ebc422c8b11089215642e88731009213646588549033232c42647ed91621fb23b4c02d005e190a27fc15f0a910fbe39388bb11821dbc3b48855110621ec2d5864b0c9a1adc1f780470cb6096427b84ff0822005440c88b70ea1225638787470d56232446588948c1f1c2c307886f915e22c443751b18b9609428d7c363021605322b6c3fd0ad946b604584cb07fa120a8d5c1a52353041c0a651a7817e17e28d2c4d10abe17d28d1c8b710114686449879ca33f030c0638032a33b1a2c8cdc6e50ca64666393887b11622302133c26704d21b828cbc4cd0905465607581ab0499464e26a80ca8a17043428551918b9612ba8c7c6d10db615a2430c8b710c14636083814ea317172c25951898176094a8c3c0f1066d461621684e3103a460e45b88388c430c5c353456d8116132c23e45678ada1b4c2b3461b8c4e18843a146158c3618543a151819c2216a470c517f8876159a8bec61d22f7131c2fc51798ba61d0a8bbc5b90e26119c34391758b561c9c42a9173919622ea336c66d22e30c74165516f84d60b228b6c8ad10f322fc43c516b8e2617a43a351698e2616e423385b0a2cf16d42d644e989d213bc06551659156458e46588c89a5734ac6a185751add34ae2bc857f1a5545861e28b14a2bf140c2828032a2bb09ac18c82a2a2b716d438985d909f616aa385c6e30e15) (ReplayFast.packedGroup 6 0x14e42ff85f6a63b00ec033531b830e035c90a53199df24bdc7675317807a01a298ac3791e25485692588690fa20a5400780052429492e3bc879f24954c4e3c593119126203a912c607016e4894120530f897e02da986cefb06fe39c2985c0ff043e02041d7837f03a24bc492187a6905f005405b882f0ea94c263c682bb260f21a43ee5303a6063a8a97bc26525ed4c1602f855102ed4c0e1d78ef8a5ff088403f92fe904f204c4135301810a1c5c17882caa5ff0f5c0e8881110d21eaa91dd23b016d4bf625c92c0a30702dc27191830f094ad601c80d703c601a495a8126a5f73b941d78efaa5f3022496a52f78e2e022417682cc9d734a4c11d4e7f9d7239fa97ac0cf012601a4979d2910f014bc607f8162a5df0ebc15d52ed8b6a13ec2ec85aca5d7020415d52cfa59e02da974c72f0e561c5c187830d06220b3a96ac71725a94b9e46687ff917e1ffa972c0d7043208ec0b192430f754b8e44987da83b71cbc04381db0e5a47340848215011a47dc95b8e4f032639a2970c6d90d9e0e4296fc2bd25bb024c96dc7dd25b321a43c152d7810a039c17d926ca5ab09ac18c82cea5a721a43b052d18e4e22b445f88bca59f224c3c54eb99d7239a40cf8df89d73063c0c58dfc9cff39fc75c81871c2d4b2e41092c587e210b23b6c76d1091215e45f8856915f22c445752c18f1a02da6b6ce8f23ee39ca486c85110e6234a421c8bf10851b2e36592c1257a4b2c8fb92c5121a4b3c78e8eb11ce61cb436787290e2e1b5c95884c909aa134c78a8f190c5e3c342b786070a8e35b2967c71701921a7c78e490d921a4b1438b81df03f600b496782cf063a3c72967c72f0e561c5c1858b12a58b47dc96286d90d9e0e4a965d2bd1d1e4b2c96251eda3da1f52965d2cb257a1b6436782a107214b1638b92c318592436397872b0e2e0224042830b1219497e38b91f5052a497c74552c18d964af496092c506664b2e38b86a11d454b1638b8b12a5871c5c96292caa58347dc36c86cf07263a1c38b8bd319a60f4c739837b05523b52365c6cb1d0f1c5c61646cba57a3a1c36592c11d1d1b2e74392c30d960dc41f091f706f639ca95fc0870e2e4afa365c37107c23b5436582a71d811b2e8e686d90e5e1b2c13b836706e20f8438b81091cba0d645bd52c39d0e48447474e878e2e4b1474352bf859a00b48e64e879d0e0f3c36c86cf0e2e4b0c8fb92bea593095c16652c385a21c5c745808905960c747514e87879e4b0c9648e86a59b00f40354e879d0e1b64367871717a60a9c1c84e878db21b3c74382d31d1a4b2c1548390a5971c5c5e952c98e2e4b12963c3771d114b0e38b92c3258b0f4c66952c3879e4b068fb86d90d9e1c5c95fc39317a507f60438037007238ec72e810903fa077295ec3e30646075a95dc33f07a60ed295cc0e523bd4ade0c381831ca607ec71148c9919623248df52b58f2a22e43b952b389ee45ca8c0d1811bf54ac638b86a8a55f132406552ad800a01aa955c4d50bf1394607187669c5b38b47288e2303c6389a728c1ed03ca3942716ce531d0a07a47164e559caa060473552a98e2e1a82953c2bd254b02dc41787d6a54722dc3ea52a18c2e15aa94fc7171de246b4774529d8e2e11fc9438485006e025294dc8a90f994a667378e591c064a5e0c18162a52b03640698df4a5271eec948c8a90ee94a3e05b923f02d54a3629c85470bfa3b82945c0e1016d1ff646587fca513188c12a52878e2e022c8d6847f1c7e126c793528581ba03646fe528389d60952940c03900cd49fe45c877ea2e71b1c3939173113d1d2e93d874aa4fb1b8c8df927b8e4e45cc4645279a2c621da93bcf2724ce3cd293ace3f24ce392a939c64d23fb1b1c8fe8876a4e3484414a526f81d249b602880a6a4d7020412e925d057a1f2c934c8b90fad499e2689252a4771e1445b877c8ecf021402480a68b4b130c2d24763904e02dc3b3878e8ea71f243e887530ec61dc4412923aa4cb1e2405b523ba47601aa931c8a910410bd617a82caa4c31f444348824a4bf095c167525d84ba0a5a92dc3f1085d169604287170b4949660ff824ca4af00b4167525583f63aaa929c55f0bf9494678091ad1df9493e0c69234a49b46b4794475b81b2063405b87850f121d4c3ad87710f36492e033800302c54926049832b0efe491e45c87e4a48b022c26180caa47b48f405b524391521e6a920c0dd23cd48fe3cd88a90f1148f63c591a102c51fae3b187eaa477001c217523980fe020474551df810a07fc8ef47f586b206141d181630fea48de45b8796a46b019c8f2c0b723ca1dc2196c8930f51075e19681d70e5e1cac916830724670c6c1f1522b8aca05da913c4b50195488e3ad83e10f9a0dc414a521186e20f82907c0b70f0a1d4c3f1920785a20caa8ffd2110f9147ee0f0824ca3d3478c8f38f3723ba47ea196d1ff02fe0cb48f48ebd03f63a8c1f0837103ae0bd477c92070ea61e5c3e491f51dc60e1c741920f2413087c0b15207a3fe0f8419681d705f63c241588e1b01b247a475e86d90d9e1dc48f89206a3ff0f841b8832d03ae0bec78482b11c3647a475e82f51df247541f1831f1dc647d43e4875323fd07ee0fd921ea3ff03643b8824d03fe39948f9c039032e019a8f8c17f034a019c01c8e64a3d30f8c18f8ee3065a075c17a8ef904ba0bec78480dd05a2)) (q (ReplayFast.packedGroup 6 0x17fc12e80150392138c94e4e8784421d7c9a584b50bfa4e947438f2524ce153c73d8f2f031e4ea49d18f32a75339ec9ca8eda9d0f1d8c9a583af08d23a1a9d3c79722fa22dc75e8e7f0f6e09029d2c4b50bf217fc11084bd09723cb48be86171d6a3cbc0cf939f80de4a4c120534ba69601fc11080b70f1222a43cd875f26d64e849cf93a38e2e4cd29d0d36b0bfa14e4795939b0a9e03fc0b2818f1e754e7e3af936b0bfa14e403f8221016e1e24454879b0e2e3c149c2869f27354e7693b8e7ca7373cac9338e82a70b088403f9384a73317fc271536b89a21354795534b8ebe1c5c9b5934b1e66135499a536b8ec601fc11080b70f1222a43e6936b1db64d761bb91f4a6971d8c03f8221016e1e2445488210f0e22e43eb87a50f0a22dc41c8771075e1d7c38b934526ba3b3c216848508ce122429c934b12760afc2fe82d1017e13540558e4ca6d71d8c03f8221016e1e2445488210f0e22e43eb87a50f0a22dc41c83af0ebe4d149ae8ecf085a119c29c82c10bfa097426a8ee2a6bb4e6498fc4c709aa3cda767c42d263e138a3b1c2210ebe01fc38b8ecf08ca022c266847f0906121401883f70ec639d49b582cd05a2476c25c8f2326ba4b3401e92f3012d39d60458717099a17e423f8465253e12e42758ef28ec713342fe853901161c5c24183e9004a00c48d6876325aa0b3c18880b70f1222a4410842d1cea3b5a3b1c4cd01161c5c24183e908ca4a7c3b193989e0b3b5c93384d11cda17f407f85390a9e05940c78ede9d874c347828e71031e05a273ac0890f1222a43e68785116e1f8c3b887171dfa0cac16882cd005a095c13282951d860dc41bf931d1cea05fc0ba53998bfa14e42164ecf8ebe3bd41e786d90d9e1c5c77c8f3301124b547718ecf268612dc23492671e6e0e64741917d01fe0dfc75e8bc303964b92767cef901124b54771822100fe02dc3c28789116e22a43b8882105ea3cac93384d11d0617f407f837f0a724a3a17ac3f101121c5c216806b0a7200dc01d85fd1c9a3b3c06482f4a72f1e2445487cd0f0a22dc3b88ef901124b54771871726320c4412c931d059e0a540bf8023005a0dc41bf81751d053bd638b84d51dea4cd619086a49deb13542fe8221266a4e4c933854f26ca3b4477a8e6f031e4e561bf9214a7274d8c7928ee9096e4d9c7935363897a12e477893671e594cd626a822100fe1c5c05b87891152208499a939126c63ba29c8c4d50bfa14e4110807f24ce4d9476893851cdd4cd626a85fd0a724b14778936726694e3e26a93878e2e0c5c352538581fe0dfc947475fa6f21d7c79f530186224c029aac2c1001e07423afc75f26f24e149c3938b044601fc1d7939106264e3c9aa5391a6aa036c0458061019a032c26180d905523c0a9aac2a926a94e3627680caa6ab477405b878b1126203c3c488a910421e1445b88390efa1c5c8d68f2b1e124d549c683d8a6ab022c38b935d1e6e0b5c261935527114e1e9bc93850ebe4e449c5808b0e2e032424183e9235a4774111807f075e4e1c9c980b6a70f088c3c58893101e1e24454882123ba3b8c79593870bce10b29c8d37927224e2a1f3c37107cd4dbe045871726dd4e469bc93850ebe088c03f83af27224e4e06780db26b94e46771825d0e2e022c8ee80b70f0a1e1c3c4878b116e22e445488930ee220e43eb8821101e0aec9c88f09259a0b5c1fb8e4d093a12029c8c717235a3cac04591dd270e4e3479b936f898603d49b78482a71b022c38b85e70bba10b427183e9090a12029c5c1d71e391d7e9c2875f01924e2c188938d271f036406d93770b4a3c0a9c6d3790e2e4e14045848307ee4774111807f016e1e1445b8771259b4b34791538ba6f23be23afd3850ebe022c38b80cd01b2033c06d935b059e008c06584c31e064c04723475fa6f24e148ee822300fe02dc3c288b70efa1d7a9c4c037012d1d7e045807f0e2e3be416582cf05a200c413284811d9e12143af803b012e39329c3c37707b94e162d493791e654e0e1b891f4a7030ddc76d537f80d64df694887d8a6f713249b953798e2e4aa4064869ea4b712dc92d537781b2033c71a537589824cda9b9c7170d3d4ac626492b0a6db1c5c04482cf00464db299ec2d726794db6397872b0e2e022416582cf019609949b653718a7205fc0bb536f804a032a9b6c0e9061d4dae0448717063a0b3c01884cf09054da626986a8a66b1c5c7788f2d01120c7406d9334a6cf13249b2c71726c70c743525335859e099476480b700764cd29b0d29100d54d7e79f85471d054d7672685a51e6d4d6e77b8e331de616a42d28ef0a3c33af478e91e1075e0b440ec800f05751e3e3c780b6a6b33a042d48e7a8eb322a43ac51db8e2e476a9abd2392606076407f8e82a6ab121423f53539d52078c72c5351830601a29a7c18302c94d360c38164a69700d40355349a52220f29a3c3c522e54d161d780110026076423582c0a5cb061c97253439e5612f479953418f0a02da99fc06f10d21de299ec3af15e14cee1d78c48a6731c5c25f84c11e2646b4786524da49a3cc299bc0b7266b1e1445b93338ee201aa998c4490ad148069008296a65f063490a5313a62602da450c8bf11421b1a96cc09325b21f42996c25d075e0b4415d532b8b524ca65e58cb1264f0f4c6125325875e0f5a991d2910fcd4c868f2806ea63f) (q (ReplayFast.packedGroup 6 0x494e01293791e113b0e2fe855f0a72153c7614ed7a4a639ca350c0c90d410bd69a3929d268e4e2c9a382f525f201fc05b878711721e943c288b70ee23b3e77c83af1dad0bd69a382f500fe3b3c94e80b69d9f1e143c488b711521dc441087cd1d9e14e42fe935f00be14e4771935f00d601bc002817f052a0dc40bd46a986461aa29abc07f004a02dc3c488a910421e1c45c87a50f0a22dc3b882b703924bec49a81d901f2004400180ff085a01a49b88e70a68f0bd49b9533b863a4aa276bc1c900fe3b5a996cf070a8e39c217ad3af05ea4a76110938a85eb4ebc17a82b700fe02dc3c388b90f4a1e1445b877103920704035800327164c0c0ec42f58e561cbc01287170192030c26c93af1df20b2c1678265061e00c4212807f016e1e143c488b711521dc4410929d09ae0bd4799529d8e2e120424e92cca3c313542648f34a3b317f49d485f8988b12244b8481b98a231242f08c44804b0aa401241eb8442088c78c4025a45a07ac012881a989b171c8b94025804a07ac78a84c9271507ae012822103d612d462685fd0bf24e1c2ff91d923c2499c2a780651e6e4e9c9d051e1896a17e438b93431be63c9a8ecc4b50bf21c5c21293431e6e37ce045929c989b31348ee8f3e989b12d49c341eb8442009403f81eb263e47620f5d32d270e3b8c110807f004a4cb49c380b703d61094110807f016e1e1c45c882b0fae1e940e48f37272e476c07a83af04ba4d14236893703aa0aec242809103c20b440568e4c83d70094795878711721f5c3d28221039201fc38687171e7e37cc79b939701ea0ebc12e8c4f18a207540ec82bb189a1d148f080fd0206040416883c50d1219548b98e6503d64ae4726532d804a4ebc771822100fe02dc3c388b910561f5c3d281c90e1a1c5c79f8df31e6e4e5c2618f33075e493612e9345189e31440ea81d9057638fe23686630cca1d142e3810302024d1a3b1c1ad2761009671f80250ec6206a8f8c8b9105538fe71f84b5097212dc9c391da9c7f0884012807f1c7e47662fe8539270e02dc3c488a910421e6c76793a09e3f022418880ca88ff022c23f4e3f804a1354771807f044202dc3c388b910561f5c3c288b70ee2135426884cd018e072471f8f251e3e47642364e3f80fe088405b8789115220843c388b90f4a1e1445b8771039238fc1d781d901f2004400180ff085a01a49b88e829c7f01fc1109397016d00960128e3f249a47c440d524d8e2e12ec25b924ca3e338fc9c3807f044202dc3c388b90f4a1e1445b87710442072403f9397075e3b5e0ec800300d538fe0128e3f1e1a134c9c54e3f896a00940e4807f044238fc05b8ed70f0e22e441587a5044212d405f80c3039201fc8ed939708da0ebc2428487091207547918e4d03c2014c0544ed78f0a22dc3b891d89c7f088425a80c9018601fc38b84cf09a63c9476b80b70f0a1e1c45b88b90efa1e943eb882b1e3e11b400393451dd24c041658e3f05a2025a78fc0bf018601fc242848709123c7c71f930100a63ba499680aa804b47c49c3938b23e24e1c25c81c900fe070436c86cf0e2e088405b87870f1222e445487a510423b3c29c933b01e24ed40458483004a00bc065831127564d5a9dbced1260238c29dac4b903924ed43c388b9105601fc79f8f330a7e11b479d848708aa3c8a9dac3f11e654cee9c384d90e521cb431781c91e7e3af49cb860726753b3e21683e907e23b3c79951f1a3e24ebc9c553539c764c0477351f1897201fc11093af016e1e143c388b711721dc43d293b70a724d7c9a991f127694d4e06381c926a54ede3c488a910421e1c45c87a5044212e40e4807f085a00440ec83af272d4ed606393b38db21b3c9d8c39102f54ebe06492a8a75b031c9a9c6d90d9e4d4c9d5c39102f94d4e11080c9018601fc38b802d01f2041c16781d903a60ebc9a953a98b2615aa9a5c0b7247e059299ac0b70f0a1e2445b88a90ee22084034800708594a76275847ea50f02dc3c28789116e22a43b88821085a4766003806a8ebf3c548be8eb083931d7c0e4937327153c162c986329d9f1c5c743c08b090520ee8ec80ca90374e1c9c5475f83921d7c3b1c4d527150fbe01b83f1091202543c0877f115222e4410883b1d9d07263af81c901ae036c06c876307de206a6f8c0610626032a40dd3871e6e45f475e47639d5645f478144139c8e4c0477944119df24c0472643ef8392036c98f875e83931d7c3b183af1d0e119426681c907de1c5c99a91da87df022c38b875f099a120c1fb91ad1e3e37c41f4847f090a11942eb807f0e1a3b5c78293871dfa097401e806b0ee21dcc45b88b90f921f5440d829705820aec20884130c761a2416a85b707dd3c1623291da839307243af8e87099a1d8c38b84b91e0a4cd4790c08b0e2e133424183f70bf211fc2758edd1e4200f40358f2f8ee222dc3e4935c9e0b022c38b875f099a17e423f84eb1e6d07263af8e87099a17e42ff85fd0a72022c38b848307ee0fa423f8485235a1d8c110807f016e1e143c488b711521df441c88210f3610b478f803d03923c147978efd09c64a1c16b80969e5f022c38b848307ee009423f872b06264dbc06580e723150726743808b0e2e1d7c266848307ee46b42fc847f090a0fa42fe85390ec601fc11080b70f0a22dc41c8789115220842168f1f007a1e1c45c87550efa) (ReplayFast.packedGroup 6 0x39d40ed80251ada3a3c04381df021239740c18ed725021dc445b87970f0a020c07c80b702ca12d425f85390bfa3c620edce75004a1c5c0ed91ad08264be472b8e810392133473f8f229d031c5c0458ecf1d02077c76b802f0212120c25a8ef91d063c9c7324ecf804a39fe8fb8ea29caf133c9d1441383b6104c38b808b1cae077c01784831dfa130c79b4e579d02104e38b84cf0d3d076e9bc8e8123ee3c749bc81db23b64de4740808703be042473a8ed723ee0094365806501063a0c20980b7096a4d0c25f8469096e399479f8f37030617f48be854f036e27c2209ce830f0a22dc3b88e7f1cc90fbe956829483b74de473a841325f23a048fb8ed71e3a3a0404381df021247dc21293431cae076c92b8ef083b7021c0ef80f923ee109436786d701063a0c05b878911521e6c1f785fd0bf214e42b5861903b605921f7c083016e1e1445b87b723ee3a0c04381df0212487c0f0931f07de4adc11d8ece9caf3a0404381df021203e48fb84252686395c04180b70f1222a43cd8e8326be4d3c7324e579de239ec7308f310102060c2a3934a882710949bc80251d0247dc20981c91e463bf498f44139cea4de4740808703be042407c802d0d9e47dc76b84250dae104c8ec93791cea3a0404391f71dae077c01680f90212104c2129343239e02dc3c488a90f36395c9bc8e751d0247dc8e7808703be03e476b842526863bd479d920f257d473e0418f329e773c049868e71265a020c9474ef59dea3a02209c71701920b3c20945a786fe05aa2d1c5a70b4645ca791c0250d9e1b5c112821b039239a42fe85f91e4318642b54ed781ae036492a93769caf39b472b928d269d39d641d938b10763c8476b83131cea3a0276bd1cf10763c84740808723ee487c0ef8e7503c203e408491dd0bfa3a0c7328f2b044a00e40c1854f1dae3cec3cb88b70f2604a428c843f1e4547761888ef5804a072404381df021203e48fb8ef91e7e3b5c04091dd0f3a224c3c58ef5016d473e79091cf0bfa17e4212883b0d9e1b5c74091f72751473e41d8f21004a1c5c93b808b090600bc8e752779076109479093431d0239d41888ef90102021c0ef80f923ee00940e48e8326be3b8c1bf8ef5251d39d6397872d1ce93c861548f20a47f02049474f219e424c7c41d8f21019248fc9b78f36a47f00940e4883b0192030c38b8e8123ee077c01680f902120b3c2098ef581ae033c7674413896a3bd425a80c9018601942098ed11cde020c1bf80b7247e4a6292bce7b1cc23c9e0408039030648d2790c83b1d020aa477ec0c90e2e030c0ef802d059e042407c91f71dfa3c761128e829dfb036c25a8ef91deb020405b878911521e6c76bcee31d0639941bf92969d9f3af40fd8e4c9d0300947514c458e5a1cac04380850116389c2578c451d3139d6043921f03be00840848e75019539fe01c93509ceb039c07882149be710b46f7d1eb0ee124d6264938690770c5c9544413804a1c5c74c8ef124ae077a0e4c22504523a048fb8ea0804b009406680d901b6072420993771e0602140eb8323099220ea209d22d0393009406c81c91e120aa40e48df32715072620984c9270e009406c81c91df64ca420984c9270e009406d80d925923bec1d781c9019a4ddc042893501960c849704413804a036c06780d903923c0c78a8413075e0aa417acf150db21b3c76e839106ee2f02012c02503ae4724012c1c91cea3b0c78e8ef5004a0c8495840259dea37bc05a84b505ea01940128df326723c6478685fd0ebe45f42af854f0a7239cc73f80ff269a1e5c45b877100ce00f476b4df3839216969709328804b3bd47678e751bde12d438b84bd0982009478c8f131be617e2012cdef098212f417a802503920ebc2d28f212749169615b872f0e563cc42d2830b1c960b5c57b4ef59cea37bc25a82f503921b6436787171e2a4e8c1d78edd1dea3c9c8d68f2d097e4e7493b837f07322f0277acdef096a4e8c17a84bd09823cb47908f349d9f37bc25a93a3004a3bec73a8def03921b643678ef51dfa3b3c25f8f0724ce0e649944ef59bde0bd401284bd09823c047908f069ceb072473a86d90d9e4e2c77c808925aa0e449944e759bde4b347738e75253e119425f8ef51ded39d626093631cea3bda966c4b526c94b267818ee5063a4db26f7cdef03ae47246f7524d8a7217f276bc43b1e1537be17a8def1dae0bd479b807f016e1e1445b877108a24b3276bc221042e1d7c0f54def9bde4dec17a81c91e2a3b0e1d78c249bdf4dec6f782f50e2e3bcc78a8089063a0b2c11093709bdf37bc0eb91c91bdf0094784802505ea3c0c26493a305ea009478184c91df608846f781c900fe1c3438b8ed3016e1e1c3c488b911521e943eb882b0f363b5c77e8ecf26ca3b0c77292fb249a3c1a76bc0251df6088417a8f0326ce4d5c77242f59dae0bd2928c3af06fe2f0276bc4b70972476c38b84b50d3d3b3e38b925085eb4de40eb939726f20bd47958ecf0442087c76b81ea9d9f4de4767938aa4a70b449644ecf9d9e02249bc807f016e1e1445b877105ea494c8ed806b00fe02dc3c388b910561e940e48035000e000c01b846d03a64d1c726848503c20b440575397a6f20bd479584d103d64de4929938b0192030c38b8ecf05964dc6168934780fe479a767c07f016e1e1c45c87a50f0a22dc3b893791d9d)))) (q (q (ReplayFast.packedGroup 6 0x3b447198e6f091207941bf8a608823392c75d8f35075707942448a6c84731ca4396862f004a460470c8e131bfa181c62441018e2e2f0c5e084671779008e01181011d45008e01181012715008e0808023089a076a047c0f5098a032a011c22100fe0404047871701120c441678023075608e440d8f3301120c4438b82cb05a20b3c12b82b700fe3a0c79b841126323cac07f87588473023c38b808906220b3c011810103b603b411c80ca87571b3c0809343011e1c5c0448311059e00b401182cb05a24c0497b82b70e5e1cb436c872b0b46206c25783ab01da032c1c8817502fa069c0d781ab0be6084c7168a5f06ee4edc76f8edd1d4e183454b84892701206e07a8797898e032a2d1c101011e1c5c0448311059e168c0ed4101811e1c5c0448311059e4c04012872d0db21b3c39586d7126a12bc3cb84d509a604047508e911d1e3a646fd8e891d36389c2d184890732399c2b7837f0a8e2f6a080c08f0f2e134c26a872b0e5a4c0449a84af0e2e022418882cf056e009436786d70202381c7898f1526a63c6478685a3091216a4739856f0a8e33b23cbc71706221a92080c07f020224d438b808f01120c4416582d1059e4c0497b82b7271e4e4c1d585a30f2e3b6c73d8f251e5a3914798837f01fe151c06a928e8f2f4e3c36786d9073201fc98089350e2e022418882cf04ae0b2c16892f70f2e03fc9958f351e523b34725875987e2010424480d5012e00543ac87808f2f1cac39684af26b239f47128489186a33fc1e98bdc875700941d58e108b4700b401186d90d9e1b5c1c8817502fa06bc2b243ab804a384c6ff8df50082122406a83a5a476025a047c08f02024a74751410182023a3c9c781c882034e3c0f5408fa47204041d28ea30756168c0478025089a381a047cf330db21b3c1cc842503b603b4047874586ee1e5a386c5a926b20dfc770408f875e1c5c4908bc1178611a42d48e8308d603fc7718f3f26d609742fe8539270a05ac3ce879b112622a43ae87db0f4e005415d81d1006a023c16881e1014e39322d1c3a527160e9479983ab074a3a8c36c86cf02020e642d18745098e1c323a2c6cf0dae4762386c3af03b61d143868bc08e8b1d143cbc3791cd91d161bf8e828e1b1cb439587171786119c5de866588b212a22d1c6d90d9e0e6499485a91e7d0eae77c83a58db21b3c0808399004a1cb43958317126a1e5c3658e8f1d3237ec7448e8b1cce3a6c02e80ed06fe0e9426980cb010a206c62243a59d12399c1bf86cb0cca198c6f586cf0e1a1b5c9c78e910ade3a842a38c01177e2fe43a283a50756168a3cbc31702021c5c3cb93690db21b3c1cc86d7271e15bc41588631e263b547868f191ce6151c2d4837b17f1218e36b86cf271e15bc49a83af26524d644318edb1e4a3cc41bf8547177d218e36b86cf0ade1cb4395871726b216a47708f2906fe2f0c5df84670a862ef479c8457095120ae36c86cf073200947008df91c0e46049284797926a0c5c36c86cf07320094396872b0e2e380c7738ef11da239bc02e80ed06fe1e5c26980cb010a24bc495881b895e119c49447979cde1b3c36b938f1dd215bc77b85470b522fe2080c1010f2d135e79f872d0e52135a3cbc2b303b5135e31784d71e6d1d8e1bb8ee289af0ebc62486071d7908e622f84d683b7009470d4101a70e076c07880250d9e1b5c26a84d3020208e46fd410189a613540ed80f1004a1b3c36b8763020208e470c476381e2009436786d71c2208e611c856505eb06ac0fec59304a9040625a81db01e21e5c91c85a9020222e440f886303fa06ac11c85390be217fc12a42398356017c9d941fd8b52134c26a84b5126a017c012872d0db21b3c3948e071c120ebc1f88c5103fa31242f886290a721d8a0fec5e1085904062d484d309aa12d407889350e5a1ca441581fd0356040478a8f0d07e211b42438f0b08ae18a412a4101896a13540fe882b0fae1e942d480f1126a1c3438b83af268a0bd42418c51189e07640ea846d05a21a243a28665020604040f085c7078a12243b38de922e507f641587d70f4a16a4012870d1c02381c6f3825d075e4d14160848318a2076471f81d483b724d40fe8e9b1d0a037c0ed938683fb4e1c49a8797247212d426a84d303b637b411c81fd1d76037c8f042399e5a037c75a41fd875e39fc394872d0c5e1b3c36b85a903fa3144624881b117217842b2881f035e279411c92c51d6537b678a80df1d6107f641587d70f4a16a438683af268a31440fe82bb18920b040ec81d508da1d143448665020604042e383c5046e37b48b94e7f804a37f406f8e129ceb3bdc72bc5a90b491e5e01282b31c05076e26a84b5126a48e405b81db0f2e395c9638e8e9caf13540128e570566381a72bc37126524e042d483771dc11e5e25a80b70f1222a43e680c3062e1e5c92f8e888f2f12d405b878911521f3426a86d90d9e0e448fa8ed51db64cac7704483857607f6007825d03b23b6c2d48ee083b71e2c44988670f0e22e43d284b51dce3bc47458ef31dee3aa42d486070be214e49d64025804a075c8e48025804a1c5c0ed8e8f010e077c01781fd1e26120c267938a8ebf13549d14413896a4e8a0fec083004a076c6b68e8f010e077c0848e5d0306487c0f08e751dae07f4940877311721dfc209822704323c64758875f03f638ec24480948827) (q (ReplayFast.packedGroup 6 0xaac6fd41c9804600940e482ab1c0d07ae018842283b705b408c41c980460aac97c82390ebe076a080d2a50581008e08081eb02023a6404180231d4600946fd845f1d423a3c0e48e8d1d36120c3c488a90f9a3a2474786d90d9e0e441bb892724be47d418e8e8a83d70aec751410180460404789832527160aec77d8ed50db21b3c78c85a9072207ac012845f1c0d07ae78c81eb004a381c075807f1e2a120c3c38789117222a43d2879b05ea39cc07f837b03a6058c0f0817f04990bd6075805d0e5a1ca40d5817b04aa0bd431443258202008c789938b1df63ac406e8217064a0aec78c432580fe1c5c25f85a923ce25446128cab05a20ae48b88ee6857713549b9410182023ccc0808023064a10448be822100fe1c5c7848ee31e6e12dc07080b70f0e1e2445c88a90f4a1f5c3e682bb01121d8c8f4925305290aee0128e1b01d6088403f8ef92606097415d82d105ae39343b392b903c224a473244118202135c799432582023ccc0118101064a3c2426b84111d7a3b8c06e8089044201fc012872d0e52386c2d285f90bfa14e42c986330e1a1eec3de88a911261e6c3c580b7097a4e6c07f85a68e1b17fc0718049047e078427580a88b4b022438b80c9263e0b2c16891e288231cbc3968211082203242fc85ff1d7a0374110807f0b4a079472645a58e2e2bca26bc1011cae3cfa208c0890e5e1cac38b875705950c960118101044201fc1928f090822076c02e84d7010a038c06584c71df20ebc79b8bdb0f0e22e43eb85a504ba3b8a2d2c0e300920214396872b05760b445df44d7804604043978f090e560c2c77c870d0822008c26b84c70bf217fc5de44d7804604047848ef904ba088403f84d711721e1c4158f3689af0ebc03f87d705760b5c72644118046040420885a510c608e43ac84d71dc1203e07091e682034cec080470da67a38c22d2c80f12411046768880f0821040636c86cf02023bc41d7839127022eea241c0e1097602da080c02302022f048be8bf913ca24ac57b85a5075e03cc8be82210b52120c45c880b075e03cc8be82210e2e30b499284670e1a307c0d59282890701fc3d287d7125e120a57bd17d004a46042d2492b875e008c110807f0e5e1cac38b830b12560b5c0698af715fa16a42348ee1016e097498449e5a2fa27925fcd17d1ce92f0608084c90e2e2f0476883af185a309423385a9183e3b8427585f89783008c080880f099217e45e083af0b4a1c5c5fc4bc1899217e42ff87171dca3aa406e85a517822fe6616846709d6307a5e0c22100fe1b6436781cb047e1ef4449878b016e11a49c992c324ce0e625dec72f0e5a1cac1858211177a2f045fc83af184a1cb43958717185a119c60f8c0188a612c25fcc025267a37d25e0c3af1d5638d40f28a6a977b088403f87171dca38cc75481e501a62bce11f8a8b15061ef423492ce926b1e2c05b480f8046088403f871710c624d41d789e50b4a16a475d80dd185a11a405b878b1126203c5fc49e59cae3c1a49ac08d09b24d6c2d248638e5e1cb4395830b0422218c1d78935184a16a499e8e4a926b3aac71a8f0703ca16a453848639c663aa477b81e50b522a0a11cc0251c06460476141018046088403f823902023b747688ed3096e03841d78863126a483c5e049359da63b4476e872f0e5a1cac18584af1c62122416b8af29243395c770486382023b441d7872d0e5230942d488631dc104060118239020224844f28935177a2f025fcc37726492f6e25b928a9783012404280eb0e5a1cac5dfc66501552ef612e83af044201fc16882bb0fae22e41bb8a6d90164c9249ac4d50bfa14e4110807f1dca3bcc070893493cb13542fe85390bf217fc2eb872f0e5a1cac38b830b095e27941d78a6d1e06391c16b8afd15ee119c5794a6d844201fc25b8a6d1c6a038405b93850f12389445492cb24e929b625b822100fe0354244918293cb13542fe8539044201fc7728e331de6034c49ac4b7016e4e443c48ee911524b2a490c221124239d41d7825d1cae3cd425b80eb00fe3c1c07080b70f0e22e43d287d7057624be168876725720784731892981fa0742490c72f0e5a1cac18584af12420ebc49589291e063cd416b85a915ed24ae72b8e4a925312245798c3505ae16a478349218db21b3c7198ef71de616a42448c3519fe0f4c1c88bdc8203008c11c872d0e5204043ac886389aa17e478285fc8eb3038c110807f08220ebc12e88630f0e22e43d287d705760b443b3875903c207540e880ff26b1218e4158f031d6e3cd406e930e905712dc05b80e101be3aaa3acc04901c6021402e872f0e5a1b3c39586d70ece02ac10784a9020e069c22b844124551046394872d0c5e3aa477b8ef30b52181c65241018e521cbc39686d90d9e1cac2578211082213542fc85fd0c6615441cc810088231d641d784110b5230923acc7290e5a18bc7198ea91dee3bcc244860718e908e6110807f004a38047098e031c0a038425b83af04ba02dc3c3878b1172224c3d287d7101e0aec16882d705a637d46ff808500a208e495c80e51bee029c07e81e103a108e61d78221004a1cb4394823909aa17e42fe93250c660dfc2a88df889af16a426b45a39152203499243ab8b3e18ca080c72f0e5a1cac25782110b460ebc080875906fe3b7475383ab1c611d667348e7d075638922d1cef31d52) (ReplayFast.packedGroup 6 0x7443d488930fb60b0415f825b05a243341b4829083f707ec38690ef22364224882905d043e09743ce90b301ba1d647ee81e506f606249144759a1121e7485980dd04ba03fc10f807f01c60dec0c492290eb2097415e926b0fb21f5c45488b90f361e1c0b280b70856113489c479d84ba03fc10f807f0f3a3f7416b82bd10571f6445487cd10430dec8fa479d84ba0dec8fa87cf11261f343ce88a902c61f640c282bd202e0b4495c470d8e1a421487591011062415a386c72b10421c3484090531fa201fc11080ff06fe109e3c580d304b20b9402082950fa21f2443488b70f1a1d843c1879f0fc602dc00a809702d60cbc21384dd221e111c888470d81020974415870d206920ee049800303a120ae12e808106fe20ac418c37f0ec7097404083af0ec60b02415cfbd05ae0af43b1c7630fb12086874907d20963f340408221075e03fc16b82bf0fba21a43d581d103c207940f490a7201603ac0d8824c8e5711a4395908120a620844158189215520ae0bf804901c602140c28191201e444c0ff92b908ae117405491b10d3612a2410c37f0b461e7444987cf10230a543fac2590f170ac4867478981c21d1622f91108e571cac81a822506fe1d143ab878901ba41ca3a2c25d0102038c8fa87cd11521f6415e82d1031206143a290728f130dfc112825d0eae41cc3af876391521f348fa475f8102038c3dd87d904760af43acc1e105a21d9a3abc25d0102038c8fa87d10f9a21a4454879f0fb2058c15e80fb05a21d168ef8ffc8e570974040870d875e0b043ec88a90f9a1b3e11c91f48b4708841bf92f088d343a483e904b08d202cc07090f908ba43ec2d187d911522084229844721ea43dc2a185e587d610b22d1d04b01fe0ebc07185a307b911a682580ff21d20ebc23485a383c208e497f446981c61d9c1ee82d123d907ee0fd8469211111ae06c806e83f707ec23590eb21d23dac83e904b0472060a1eec081010a0b0415f825b05a249b4866418381fe088406c83af0102060c0ec81d103c20f7487e85a3030e429c07285e48b47088497885a30f3517960bf818f0d9e43ea1eec5e5251e05ac2f4879f0b4a0f722f2c5e70bca4c4c1ee418381021e9c3d488a911261e6c3ed92f1057e061c0c182d1214e4ae4805446b83f608e42358f5d210a420481a80d901020974112931b23ea485483987cd030622a47fe87d925720b4415e446b80fe088423583af04ba0b043eb88b914d911ae23591008d9f186412746cb8c32094221cc063087111ae110846a8b4f0b0426bd2e30f5107ee0fd8469044208e426b90eb21d23dac82580d9031a4c9492585a590d2204226bc22109ae3dbc82b8fd7031a033c90a44d784420c94235d0531eda0364997432584424c9419291f488d343bc88d8f7320ba03640c68413843e0f561bd9214864b1f34454880c84730ddc1bc904a83f741f48448f5d210a40d41bf80d9031a089490a41df902620c20e4c8b70f45008e012872f0db21b3c3958023038247dc0e483930d9607ec7088e7b262a2eec0ef92f91de20ae457382a5060d077e01191f703f639ec98a8f13044a0094708808704723ad490f81df03f203e473087f505623b2211cc1fb03923c0476d86d90d9e008c8fb83931cf64c547898bbb124a08940e086cb01ba08e477892bf05a249049668f32847347d415c91ee83f7008c36c86cf23ee0e4c04381df005a008411c81fb27160c8415141fb80460c940fd82391c76487c0fc8e5d007e07046b681c91df60094703808703be00b40f080831daa0dec1ea8ee7257e0ac497443d581a647d416b92d88473008c8fb81c9064a07ec90f81f903821b6436783930d964ca4234846708260f542d2875706f208e21eac72f0e564be418580831ce2393c7128e6f007e034c16b8b1915e20f541d244138046070436c86cf23ee0e4c36581c9064a16940fd872d0e561d143868238864b020c01181c10db21b3c8fb83930392135c1928d6d1d623bec10c846b1daa4be41528ee71d820b4c9c58413248111ae0e08d6d0432020c365837b17962eec234924105a20ae495f8ee6864b008c0e484d70106070436c86cf23ee0e4c365932908d211ac97c82a50b4e473411281c10db21b3c8fb83930d9603e4084875f064a3a943ac8e52864b08941bc83248ebf089475f8e5b0eb30de43fa45a78106169a235c0230392135c158846a864b03748f380b717761e2415c88a91cb21e6c19247578e5a1cac386cc01095d11ae8fb86d90d9e0e6404181c10d964ca4234846b0b4e021c0ef80f902121c347538ea51ca61ca61bf8259008a0a5400a92d30fa11c3604381df0212487c0f0822523ee1c3406e80b723ce1e1416888b7257e1edc11d81811caa0b4c72c470d9da6396c75f930d04b2486419245a7a3ee39a47388e6b043603748f382d105a64afc73744d7804a381c26b85a58106487c0fc81e103f647dc0128e051bf24a546fa8df7044a00fc2d280930efe22e43c38bdb016e384c25f917d1c31169601282d105ae4afc70144d7a3ee009470292851bf237f411284111bee03ec0c0802523ee37e4041921f03c208ec3dd87bd1152224c3cd878b02ca02dc29c84b5097e17f470c441182124732192c0fb0302058a17ac02f084508e611c932883930acc0e442bb81f61fd211cc46717890726012883b1c35008e01280230392))) (q (ReplayFast.packedGroup 6 0x1dfe09484f90eb3145c8b941998f0a405c84483811ee600e488d80d901fa441412e807f00be05d40bd802d003620c40f08759044645142a8914303324a043b88773116e22e43ea8795057a049c16882d3069a0a4486c47598072036403f87590332450c2a9855122724dd48a247598072036407e825d00fe3c4478792810ee21dcc45b88b90ea21e8c3e487d50f2a00540e881d324ba47d415e81290c7a13f41d883a90e020b642db9172870301fc882911b070203841ecc45f22810e061c083ad85a60ac486c438184ba0b9e8f682bc841b07ec10683d90f9a0b9c1c0907d1f7a4204839807d05ae09745de438184420e045368f6d1fa242ac06c803703ca0674033ceb900cd0e0603f90e91ed6429c7e683af01b2079401b82d70eb10b9e3c2892f201e420477590e91eda3bbc7e880fd007201fc11080d903d20e040bf92810ee21dcc1bb9249116e22e43c6829925fe0b9c17487a310121e5414a83ad03a60f6c09482610b6e1be49594381a1d23db43c2900f00be05d40bd802d00360e0412c90cf032e07a47b680d900fe00e407e92810ee622e43bf87950126049c168834d05210e0606c822100fe00e41c081990fea444a1c0c1e901b2088403f803901fa4a043b88773116e22e43a887a30f921dfc3ca801503a2074c04a8093025213f41d683a70b6e1a541c0492f8f0a02044978ffd20fa3d747de803904ba036416b937f057924be040878504420ebc6f5825d125d37b67a781e91e8937ae0408fcd20160b5c07e81e9057e135c0e8478580be069490e43d98f9a08340fd805f07b242048748f6d044203643c290ab1256403c02781071bce06a40bf911306ee2f4c15a8deb1bda03a48888df78c1a4e7a6f6c085014e02ac0f08697245219f412b8de89bd7021418182830cfa37a631f80329bcf041c6b6c05f02e924ae06c819303c63ae49404785a1d20364110807f1dda0214072892b02fe0694807837725021dc43ba88b711521e143e487e7016e0a5419584b504b20b44867911700a21a7c05380ab040a080c123869719db1d3c3a1492ba1d2017c0ba8107201e00e40bd822100fe24ac889819906ee273a495c0d90feb154c2a8910f26ea44521c0ceef1dd6005414a82970c7a0e048b943d9841a07ec49587f502fe0f645368f5d01b24d743e8d33f0fa10f660bf8f6b20fa429c06c8221075e020462782c1001e001403387710eea22dc45487850f4620243dd80b703b20f6412084b50bd217fc2fc90fc989f03645fcd21b0fb11fd65fc87f51eba41cc1bb819d139d311610d80d904ba0204042819325021dc43ba88b711521e143ea87bb0fce02dc15e824104760cc416882d309be078483b926f21291fd602f8c45243a1fd2622c08104ba0ebc16087d911521dd407e85a703c63d8c600c0d923e51fd6040825d075e0b043eb88b90f0e088402f8f4f01b202dc25a90290d4e02f43fa817497f3017c7b5907d214e036411083af177e48748054bbf8326078c579c7a5047524ae040820d03f62bcc12e8bbf02fe069449588a90fb20b041d78f5d1ffa3cbc5edc0d925012efe12e808100be05d4016801b01f204440838bbf1d2a3d747fe80d9007220c4101937f057a0da416882d3052241da5e0c4a50c352efe07291fb0b4d2bce0728081041a07ec7b5907d01b208841d78af302fe0694805803901fa019c3b888b70f461f540e881e107b92bce02f8175020e402c01c80f9075e088406c8081106207840e893610f4d20c6072824c8feb03e400d83af0102021416085a70fae078445c80a70fca481a106c20d0f9b421424190ea8e1b017c0d58174890729b4880420d83f61c34418908109061f32105c20d0e82082a3e6d0ab06ee01ec02f89cf032a06848079113020e11749828179222244542c9860717991eae02480e3010a1d9c054814d078e1a6c1834483844201fc02f81ab02ea041c80784831fa2034c01f81e924920b943c5478d81a6088403f87d10f921f3443488b711521e343c187ab0fc6203405b809503a60cc41ed85e909ba44548be91108907465410287f500be06ac0ba8107022605ec1bb82950fa221a43c68af32222038424180b7222a12e42af910e95e7403c776845d08a6444c298910d033614644e94831810209744188af314da3ef483982d7177b0af43eb88b90fca24a257ec0f9020e169c57bcaf703ca078c7d04af79f8607a480147dd81020ebc16087dd10d21e0c2d3800301252bce12e808501c601245369073043603741bb91f517a61f243e688b711521f8c3af832b032a06841688ffd212e1d9c055845d08ae082434b84a894db09744f2c081075e24be16087d9115224ae3e6935c925303741954921857a1f74434878323f6024a431c1e1232920ee1bb83249063017c0d5817501f209748ca81e10b4e0974040837723ea1f3445487d9057a0b4c3d4c2b120ed169e0408221075e169c0e8470da1d241f40408221075e1c3485380dd0f3a3f3416b81e5057e1f7443487830f5620ea3cec0dd075e0884071879d05a21d9c0f087a5047e08ec0bf81a1032a43ec805845d020e43e4982860721f91e9604087bd0f72224c45c87db0f4a4d523cec3af01ba02048f682be8f37491c3eb470d8102017c0d58175005a006c07c8111020e402c3868fcd01a60b5c01f81e90eb34b7415f470da32a020476c81e10406) (q (ReplayFast.packedGroup 6 0x1f84198832b0d1e0baa463ceeb1dde21343b285ab0cae12ec887844522212316234900f0072036414a880d8ede1de4035480b97b6403c234c1ff106108fe0c183ad004602dc1b88469047e3dcc85991f50ede1de40ce846a847f0974040837123ea1f2c3e7876f24d21ef4988877905820af41d782d31eba41cc83b80d9188a22c410d8ffd07b640d4960823f0bc705fc037423f820e1fe40f0823b047e067c2f19097260a42623fcc1070fea1e760bb8705072111a612e837108d23dcc8fa87cb0ede49a43bc82bd05a24ae4600901688d30dc412e91f50f961dbc934877905820af41d782d11eba4ae46008ffc875b060c01180b706e21cac2348183004602dc1b883ad215642043afc0dd042e1d7c1688e5103c20ac4867825908c2230c0d091128ebf0cac3f3929b10210eb6040825d075a4224839821b01ba0b9c8fa82d10f9e1dbc8c2929b1ca21ef496087e30ebe078411f83310342137c84b845d21291d8e07e85a6875b09748fa87cb24d20b0415e83af075911a60c18023016e0dc4234872ba23642143b19100872f1f6494d8294871f0e3c36a839688d311a4882872b232a080c1028767035611c6158900f219e0dbc1ac846108b2444c29b910d033614644e344698306008c05b837104ba47d43e5926905820af41698469075e1ea2234c25d23ea1f2c93483ad0579060e01180b706e241f487790e921d60ebc0c18fcd05ae0afc3ed9311125d060e83e90ef044243a41d790eb004602dc1b8808508d23dac06c81832096017c3ce90a707ae2314406880b20161fe4934804f020e0b0415f825704b60b4401990cd08e20d340ce83a28f3b41f40c1904b01b208841d7879d02fe0694805803907ae01a4948880c8f3b20c43ce81ff20151e7683e83af106207844634469a0fa43bc87483af21d6008c05b837108d21e7485391950ece078480588c781fa4bfa462c217177d230e06e922888e3007c23848c180fa49221d2c07d07491d2e387874a917f020497748bd81b6138a45dc0fd256922e6387927c916f01f497a408f80c6023a458c219263522a603e9388914b1c5495d48a38e1e474a44ec70f236d19ae388866a8cd31c4433446678e22199a2d7c7130b5d16ae38985aa8c9f1b9432746518dca19420e8c07f03a1025e03e8096857b020415e41d380fe074a0ecc07f03b1024e03e809288df020c23741d580fe0752236c08308d9025603e8094813301f404c435d8dd20d7228fc6e70a3d148e37385228a431b9c290451d8dce1472160c081058111ce04184728e8f1c3c3a343b38e2a0eca2d8c7130b6116b638985ac91271c4c8b343b78e2a0eda1dac7150769146e373851a8e931c3c3a4474d8e1e1d3215fc081057d22468b08a8c8ca71b94329464b8dca192a326c6e50c99222e45888a2910f22c4443484f9162213a43dc8b110f521ce45f88a4906722fc41947f991521fe23e2c8a90f8920a645b93408ea322dc3a84815916e20a2082c8150209201e40a88068fe720543f947b3902a1eca115c873045521c6439887090bb21cc42e485190e62142424c873109120de43988368f6321cc3d843f3913a0fca444c89d1121220e44e8888906b227441a487d913a21f23b2c8cb0ec921ae465888a90d3232c4414813902621aa41fc813107d1f1e43487c690cf224c43348539126214a3fdc8930ff51ef644987bc8eab22e43aa47c391721f0a393c8c70e4d229e4628726914b22f4393489f91761c9a40bc8c30e4d1ed646087268d8f229c3634791914a1b1a3b2c89f0d8d0fce40b83f284571ed411541058f22041200ac76500291d863b080148ebb1d7400a47558eaa00523a8c7510029019e06b8066925f0ebc11083d6925703fc90448098e264bb23fac055235d11f6045847c815f021405740ab810a02aa1b5c6ed06d50db6376836c8903022c24046798e2e19e2151c06105450b3e04482ce8593022416442cb81120b2a3ebc08922dd0b3604482cc8a631bac298467d8e2e19f2336c0890cd905ee02f817a82fb017c0be40a9810a02a2053c085014d02b604280ac82f3017c0bc417780be05da29bc6eb0a6d14ce37585328a5f1bac29745358dd614d233dc7170cf519fe38b867e8cef1c5c33b43698dda0da21b7c6ed06dd0d9e376836683bb021c0ee47d580c245723e6c0251c2d1f260128e108f4700946fe4795804a37d23c3c0251bf51dd60128e068ecf07fc0d8883087b312943a1420d978209520fdc323255d066619190fe816f07ec10690ef22364224882807f04ba066485980dd016e3f74197c2d705cd02de88d8199216603748448217220a097403f8085016e3dcc0ba9017009e379c0bf81a922860b9c1688df7228203a423580a70eea078445487bb047505d610b892a816f01ec0cc8de7202e017c8598175032a00b402480e3010a42cc882911b016e0b441698767015643642e9820f07920a4205bd089202e078c06e821704ba01fc15e87d711721e1c3dc87e5016e08f419784df07b10e0602480e30ece1eac144814c8333441412e908900fe446c3c2901703323f7406982d7007e07a496f4199a1121e1480b80fd220a097403f911b1e223c3c04280e507023dcc06c8039033205fc0d6928122861dc43b988b711721d443e487d50f2a005492e91f5057a18f4380837505a20b4c16a82d921b20144053878d83c2) (ReplayFast.packedGroup 6 0xe04194805101ca0974040829524ba0dc43808dff06ea11ac3b887732546482c15e82c105a20b5416c8715014e0f7c0f08323205203f401c81270ea204a4374863d09f241b40d6875922b10ca6197825d010237fc82381ad034a4394194900705a20b5416c80fd17b600e43b887730eee1d448c2920b10a60a5492e83710e020dd431e878d0036014c0be90df0a721464095839d0b0d1e367638ec501ca1e34053438187021eac3b7877908d51eae02880e50f060b4405381e101564ae416c82d51bfe381c012825d052a0dc43d58c4f0f9239e2627c0e514251eae12e829506ea49743808371090a37fc06c80810f5611ac3b887730ef64a8c905883f05821c543e48ff71cee03f401c8751025218f427c88a10eca221444f86590b7a12e427147ab8f9238923c1c25d189e0af21c0c06505690cbe06c82d3118d0ca606c825d118e0af480387d925222f6a127c199049e0ca407080d307010ca612e80811c5a0cbc7a2430984ba02041978fe6849f093c7b1830901c20ca2184c7631c2d093e127817f01ca0c2407087831f0611a47a7819b25123e123c1c2b102fe03843c192b903fe1eaa184c0e5016e0214127817f03320c242348f4f04c23da40288e071bf20b440c28f5700be02043e4837123ea1dbc7c48323019612d426a92c104463e1a3e4cdeb1ad90c260cc82b108c237e416882d32572401c0cd90e4849f0c2407080d3049e0e067f3845f1e89093e18480e1049e3d8c194c45f2181093e07080cd0332093c3e48e0d1f060e040288e2705a20ca495c80a701563d3c10284a11ef6284c6ff8f57035a38cc7c24e27816e066412e8e269c3302a45e082529427381c241861b04a90e0612e8f6905a60af43ec929b052a0dc41c08f4f0f0a38621c0c2611ed1093e07080cd0332012450981ff036202a4127838109d6041c7124e338a6e14646474a138562284a1ecc4a30c4e37fc1ec4e259bfe41a2509c0e10f07117c811826121c50c260cc825d142638cc7e18f6305ae0af43ec930725361e0c14a8371061238946ff8de720790c267e18af70612400a719c25d010238b47a282d724d60af43ec930724864a6c3c1829506e238cc3c28f57043e03fc0b292c10a7210ac25a8f7f08720fa41fa876100863dea719cf451bda0c247a747fb8f9e1fec1d14e2d856238b2718cdff1f6526ee12a89bb0b9a084c39f83db0cf538b612e8e1b81021d8c17382d71f910c2601f8092860b0c2439f83049427066405b8a131c363d8c70b825d05a6389e15e92230fb11eae071804f01521a6c1838741078e1eaa712c1a71c111eae071804f01521eac0ab810d0836471c22e84a89c3703940ff824d0362069470ccdff1ead284e5098f632006098470bc2b12145384e34588729c1337fc81e4a1394263822708d18524e1382605b91c91f11381e02880e50602380610180a69bf71a5c3a14a13833237ec1698a13035637fc158904694270b4c02480e505a202ac72882051c020ac45094e058446380e26092c09bd700b4088836905210f6673d8e7907b241a2509cdeb08c2116422f90e50a6e12a428c86971425380615890069bff0dec8fa9217125537f619180ca9bf706646fcc25d1beb02041734deb8562116486f4c45909a176c2d54c018ee21ddc3bc88290f7a1fac12084df06612efe11d8bbda4361eea494d29100d1232e10b81e30072019a463c25b0076231615e937d00d1218e34c830a8ff3010412d809325b60af23b1c08105a61d8a3f1c3e707c91f86079824e8f1703041ef476384b60b9a0ccc199016d1cae1fd83f90dc106660cc83e289bb088c25d92648907014418180ab0d2e27e21f2c069242624aa1edc32307c909861698045047f096c1ac82bd04fa060e3e287d8816f008c05b8371030608fc395425783d21d8a11fc23f04ae098484091051fa242ac11081e507b63db401b819d00cd0f6e7e890ab21020eb60f282990f150e9e0d082e988c2444a14cc0d300820b944604257804602dc0c18261210208fc7e8838f01a60dc41cb8f6d006e20348828fd1071e3db401b80d306e20a5414c8257001e096486783a711820b44174900f034a041c02a81770e0a0e441b1829085d3034c110807f032e0ba48f28bda874f07840f4900f034a1fe2174c03701a62304174822100d61dc43b987790392468c93f87eb03a60f6c04a83310df217a426e8894872f1e2c175c0d30082096417282950f9649fc431809284c3060c11f8023016e0dc412e82611f7a0b5c1cb82bc84c309741cb82c1057a0ebc16b8fdc847f060c11f911b0906421212fc187125508fe1d68183004602dc1b8823f210244147b6822101b2097c85588b102ea414c807804f04c205fc0d491131bee444407482eb000a019c03481e10ef21f8405342eb852a230c8c281e10fc60e9c0534261833a0dc4458905305d60a54002825904c2019a3f0c7eb074f0b4449442eb86e222c482980d90f9e1dbc3de877904764c74130c1e10ff2433a12fc0d9220a088403f808506e203941c7805f04be05fc0b681a5201e2f6c3b88779230a20a43f58295096a0cac12b825905a2433c88b80510d3e00cc05586970c7e19f212fc37108d2403c462826104be096441881e1032e00e407e80d9220a088403f808d17b61dc43b9877903924614414920b0fd607440e9829902520e9c27b85b7118e))))) (q (q (q (ReplayFast.packedGroup 6 0xb6419480e9212a090c0f08231015e1214037934909c50ca674a8e99014e02ac0f0820704864254263878c8487041c19481a9212e18345de8242865335b49828371212e47d430687cf0f7a090a16cc25d01ba020417382d905aa0b443b19077079e3ff45ed87710eee461495187bd23ea0b041b88375076a1ff48eb8051045a3a5c74980a7015607842e98243041e1cfc1e4889f065216f430589f9191a167484b42618ec61ea2127c0dd0ec641dc028825d01020b9c168824f1eba09843c18ffc84c3037401c8bdb00ce1dc43bb877903c220a43de87eb014e090419880e909be4252127c25d01ba020417382d1010a01740718e5103c247e425a8380845706640268fbd04ba41cc11592b908d20b440d282bd105640d2115c04d1f7a41cc0cc80b704c23d7419790771c0e014412780b50162039412e83cf1ffa2f6c3b8877b230a4a8c41f91f5057a0b041b8837b06ea0b4416a82d9206a0ed405380ab100a201c242822b06fa42543e481ad212e180c271437d840a3ff47038e951d2e3a4c74c8bc1094212948488c4f035a0f6c84b85370e4e19ec28c86011a8109863b3837c849f093c3b384691eba069406c83d52069093e0728e951d323ff413090770cca038406c90951eba093c81a81ab142519967fe80e5010a02041be8f5d17b61dc48c2882923ea12d41bd903500be0e06065832321350df67fe82610f51093e1bd8756809b02040cc80b7049e037410b837d009a05fc0d08189032a3fa47d98fa1020e35b40bb930506e2154c7f591f50fa23f92026c0dd0102085c0268f4500de1dc441484b509063fb2026ce3104ba037470d8217045a01341c081e115ee069c3fd438181ba08ec3db8fed06461dfa1bec24f033202dc1c0837d033a085c06e825d0102199417382d10f07248405e878300dd248602780dd014e07845df47598c1a01bc949823c8ccb0cbc10b80dd04ba02046ff817505ce3fdc80382d100be014433280e9204630047164665810a029c0f0875923f10df610b80dd01020df40bf81a1031206547c28f571e9e041c6b68177260a0dc42a98f8723ea1f447bf437d81ba1d8c7b4805104ba020417382d1042e37fc7ab866503c2078c0538f4f01d23e0c3fd81a91f0a18341be82408ff7041c6b6814d06e20d343fd91f48ccb47e425a84831f110e06042824f042e03740cc8081016e0174071838102fe19940c481a11242041c6b6837123ea1dbc96084b501960c8c2309158924311848354381849e066405b8e3f1c76390402480e3042e0e0449081a705a20b4c8238e51015647e409d84b520da0c8c70b86a29c8337fc0cc478d894a1e3271fc24f0332078472882d1124124ae1bd892a9c77038c33247f985ba1fe2719c03901ae085c03f80690ee238cc05e877e8ebb46843ae4e359bf212e403191229c67036c03487710efe20a40628df886070c0c1808742894703a410484a3015138b6066806e9c4f093c8394e178d2e0ca2702c54702d537e625a80cb064644aa462c4b501960c8c88b4381842e097422f838089070c8c35343818092017446282d105a6029c0f083811bf247e21c0c0a7041202ac0428381090612a21c0c415083638141c081529c0b04cc14280329bf3438c25c844d21c11996127819908be097411680490cca2312490c0dd1bf1199616880a70156174c107873f0cc9231606e8df48f1b18542fc4759896a37f4814437d817a1dfc3db43298cfa1904148430985a202aa127c19904ba093c06c832906123f0c16b8037057a1f649488e0d00d10c26194824f01b2066405b837d017a03cc184817f0efe1dc40348759006e0694718430981b209743c688c50612248416b803726fe0af2490c081034606347f48fb30f0a041c1b8930523ea3fac26ed29b09b9231612e8e1705ae231495182bc918b1dc406c803700d51e3606c825d0f1a01bc3b8918525460a5415e837105ae1e14718478d8eb21e0e3b8877f84ba1eaa3acc0d917b601a401b8fa086fb0ca412780d9033209741be875902fe069471882d7006e23123acc0d904ba02044908759034606347f48fb30f0a041c1b88177260a47d42a98feb0ede38147f2475984ba248406c8e310eb21e121bec329049e03640cc825d01021e340bf878305aa0b6416b8e411c863e8471880fd00722f6c0d687710ee64a447f4918525461d44905829524ba0b0431e837d06ea389c7f3877f085211147f24e278c7a03f47218e410102389c3bfd265038a1dfa713c3e9096a10a425d8fe51fd6157c21c478382fe1e0a3c6c329049e066412e89211f421e341b891f50ede1de470b8bda8f1b066412e824f12420ca470b878c9243036404082d7006e248270bc1971f411e3605b8255049a1734109873f07be0c8c33d89f88653093c06c819906521e34706c081032e400c0bf81a3031a430c81e81071ada05dc98283710aa643148fa90bf04461f463b78e028f1b0ca412781990f1a02da3d5d18507ce0a523c6c0d90eb20f6c863475986e2161e3e891f489f314e421c44d783a2135c1604381805a0a42194c24f033202dc072832902fe49640cb838088d7099c148438182fe039406c80250102397c0d18763204a401c0288e071062081412a85ff0c4618643129023204e1d0c11184bb060620a40558839090a22f2194c0d904ba0ca495c82d117f20af2194c0d90fa2) (q (ReplayFast.packedGroup 6 0x90c126425f816e3dac0588fcd019e00dc874907d21de097c007877100d1097e83e90e9016e3dac0588fcd019e00dc026806903ca429c07890ef075e1dc495182bf05a20cdc18b90fe83a3187412940b1809a039c04280b71ed641f487480b1214e035c0e8822b21de0c5412f803b219a0bec19b425f81ae085c03f80690ee24a4491b828120960f9c12f428180be032c25a9264849f173c3a1422b801e1dc40348003000a169a007c3af03924a8c095800f0581074606b80e703c2078c96b900b219a013c05382d1118d02c602680b721d241f405881d1245a43ba0e8cf6b065e07fc80580fd007204ac12787a682570ebc11081d0816301340738085016e3dac874907d03c24b5c866803b065e43bc18a82530bfe04ac05880b301b643e4047861d0c4643dc87e90fb0a7e01b43b892a310c208ac1ee412b849a00ec12d80690256402c121c1a50fc6412a095c7730f86482c3b8807f01fa0d643a8827d050204ac168840d04850cbe7b592d7219a00ec07383af07ba0ca63ec824fa52201b2121c0a700a643d20bac3af02e908c633d8bc28457072c2f8418384b60af40c1827e841b053c0ab810b06cd08162c78501238d070e30684e282eb085c57940b78566013605b804d21d64214880807f02ea05fc0e18f6f033a068c0c68197215e449c82b901308d21e140838fd706e24c140bb80cf23ea44a42a9876f0446380c89141c38386081412190ae840b0ca411841c3a2020cbc7eb824f21d605fc075833120ae0814875807f03860974960930704550816102820d1c6a009c0bb433180fe087c0c8837b224e47d422e844b0ede449497e9122865f0ca4127d0af0342093a194c17f08d2404c0cd824f88c2449a0bac04d210a01fc88090eb016e05d47b78dff20ae017c12790af042e035c1948fd7006e01a43b888290efe030405e8df88653021406b821700be01fc0378771230a20a48fa83711bf203a48928e33041a404c184c10702f9093e8808dff20ae093c06680db019e44947eb8085225607ee02f81fa85d347fc036424f9bfe415c02f825d00fe01bc3b88773230a49fc90591f506e21e1480980fd00721d441f4824f1fae07a43fc8129012a4354286848508164484173c0590845093e03f808501ca37e4414912b044609848944175809a43ac880825d210a05d4857845f224a037c10b807f089a1184891912709721834917882924d21edc15e823d05a207840f28e511fad090e06f8204840749fc3dc4175809a05d410182319fae0354102c45f2249080e026910121d642146ff9057035602dc3b3883107c2404c0f0837101fa47d43e5920b0332080a0bac04d220243ac8428dff20ae05d41028fd683870ac4875825d00fe435402082dd0ff2113422c82bd0386448c890930707d61d82102c25d040a0dc48fa87cb24d208ae15e82dd0405083625c84bb2246157c89442058f0a404c0f487f904070ac486a4175809a440487590851bfe415c0d580eb016e097403f8eff1e0201243b388312026078410180fd07c20dc41c5838323ea0da43e5876f241649a415e82d1015605d496082232252066486a8291005a099c2ac8176833301141ac812682eb021477f8f011c6a0834892404d83320134840807f02ea05fc1028f6d01b206740d1818d032e42ac8899053201e11a40838fd102ee4c1401b8553222a443c1119374840b08141d390aa840b08147e8822b20a60e5c075817f06e21e140bd900f033607f4889422b83220ba2102c17f0ece08120bac199009a420405b822b2156085c1188f6d02ea3f4401b81e500cd05d603f80dd042e104c8298175201e0b9c888824f04850b9e0838df7222606a4982911509764892121c0dd01d2090c0f0823b00ce1efc01e87eb221a0cac2508308848703a405380a905a21284195910d0fce00f44944231a15642041d682310ebe3f42118cfd101c60214121892b20a6017410b80dd00fe0dc417381a704610b9e071808500ba085c03f8d6d020e08c680781e3047608c43db4243842e03743cf92370fd61edc195823b05a207840f28e511fa108ae026822b01b21e247b6422b816e0134840822b04863f441738223222a445c175c4d509050b9e03f8f6d006e01a43b88829096a120c88b4243809a0664840822b1eda104c829805f016e0214072824304464454130911685b30fcc3c842618646464a127c07f006a013c028805300d2403c867910d0ee603f412c835924161f0c3aa812b081a0a02121c0e5010a104c829805f00fe093c0d2900f04862f6a127c0e5010a104c829805f00fe202c121c77104632314414422b816e0664026908104563f44118821f20a60b640d5824e846301341158fd10332420411881ab0362414c121900e846301341158fd1016e0664840826104620b663c28371072d08c603f905301fe08c2130cfd12102403c1219053049f0ac48408fd1201e07a407590cf060a0b94175899d06e226ea121c0fd00fe08c61bd8426845702dc0cc804d21021d9c908822b043e414c0d582059062080c10284708457021403f881101d601743b788c5258101360cc825d009a0b5c0698df4809b01347de822b0486389c0ce81a10461090e0bf84691ffa065c0cd82319eba118484b422b833201347de825d010202dc11580dd0ec60b9c83b82d100a2093c05a8219043a40d484c82611eba) (ReplayFast.packedGroup 6 0xebc0804003809a02c400180cd02ea3bb477881991eda035c06d80cf215644447e8823f210207348078ef11dda075418a833705fe0bf4007861b03c2094a0eac259201e00e4882837705d20a520ccc1750006066485580df0e890666001817503323f4406a8744801f0964007419982ea3bc47768003019a01340248199040e4ae40ff81b105fe0bec054820d0836173c12887430c4e12a20ccc04d016205d4840900f03aa0c5415690cf04b201141ac819903c2003e00787ab0f25066612c91951ca2414c1688199125507568828377201e07540f082ad219e09640078295230a1e4a0ead19525ae394482990cf05a2168c12c804506b2066613e87c70f3d05d600180cd016201340ba802501ae036c06781991d2a41cc84a8fbd03aa3ff411fc04f257207fc17e8e1883ab00e411f831503a908fe844803906ee0ba48fa40fb86fe03ea0ccc00302ea033c06b80b1009a06647e1823f048648b47ee424384ba0ebc16087d924864a6c2d18fb327061e1211fcfa114da3f7418a803903ab1dfc3b8806c8333000c0ba80db01ae0334058804d010a06640ea823f218238240fdc1fb218d08fe02792b903fe0df412982fd01520f6471241d58332000c0ba80d7016209740ea89e52165075612e92b905a20af43ec9243253647d41b887850472090a0ccc04d245a000c0ba80d7016209740cc90b320060ebc01c82be8333000c0ba80db019a02c402681d505b203f4536803905c2014486c823f05a2066405684eb04a50b8601c82af21b208fc16880a7033307840cc920b0ee601b216cc25d13ca405a15fc3290581075612e89e5228105d60268175009a48b40ea425f82a61744108420785fa081c728423b911621642d541d5809a02c412e82b303a908ae12e81d593ca3dca001c04d245a000a04ac315066d000e04a80030162013488283770392073615790ce8393096498e91ff052904a61a08366812b000c02682b31ed9003e07e8198800702c40018095001d040e2688438812b01bc3b8825d1c21003e001800f009a02c404a90891f7a00dc7978068812b422404a821b20e6040c3b8931d00d241dc01c92d703fe3ff2081c25d230a4a8c8fa83d105810256844809520e6039c12e837723ea1f2c3e7876f24d21ef43bc82bd047601a416881e1006a029a04ad08904ba0ddc8fa87cb0ede49a43bc82bd00d20b4401c92b91ff9003e00180b10102013400780e701e203d412f822b1fba42cc8a0803703ca37fc465875900d2417480b91430ee2041c0d49305105212ec8a2400f800602c412e8081009a040c0e4822104be003c7ee803700d21dc43b99185254649fc90591f505820af41b881c5039a0b743c280950ea2436480b848507d204a4286840b05ce44ba007c221001d072602680b10006040c12e8081057e2fe41608715075e0ec47878fdd006e01a43b887730eee4614414927f24161ef48fa925d096a0dc438081c9202e1e1485981e5012a08f424285ff09b613c48a041c98392075215fc04d0162000c115800f801e451c12bc317066d08c634b867c845709741d78bf90581075607e81e90ea2074c04a81290c7a10a427e840b05b1040e12e841320ba0ebc11582c103c21f64948931d00d2411c01b92d71f65003e16882fb118e4362001c04d245a02c412e8081009a040c07680e701e203d47ae8f731ec63d1412f8f83075e07943d284d70582003c11e800324d21df491784db0129040e026810302eb0acc7ae40fb81f62ce40b1410381620974040804d0462095c12f833102ea382c7078f731ec60ebc2d387dd001e1e94160800302060b7c170877d047a1f6c93480950b7e0cb4917889f188a07520bac7f9057e1fe4156817521450cc6046825d03c2079457b8f632166012c1d782c10fb2490c3e285a3207a2bf40d382ad029a428c1a6804105ba09f212bc25d07020e0c7b983af04ae4c2c1608f4f1eae1f64198878487071fe415f825d075e169c16080f90fb24a6c36793830e190e06046825d03c20e047b98ded075e0b043ec92430b463d5c0d2824c87030e046ff919520b90e0612e83af05821f6494d91950d9d08c6058825d01020134118838104be02dc7b98f45075e4c2c04282c11eae49a402f922f096a032c18b8f88870308c4058825d016e3dcc7a285a7261603f47ab8f4f06fb069492c4331a5364e0a15fc2ad21b108c6058825d010208c415f825f06fa3dcc7a283af06610df612e837d13ca3f721bec05d04be078412e8081010a394416882bd24d2489c91742bf84620784058825d01020afc7b98f45075e0884198c08505821f649349243245e168c25a8f57065f017c06542bf8162097415f8fdd075e0b043ec92430b4646547d942bf84ba394416882bd0fb2490c94d91950d9e090e495905c84630784058804d04620afc7a2833304850afe18b8fed03c20ccc728425f8442085c859424383c239440538f63009e078c7a74231809a0c5c12e82311f12013418b82531fda012427580a88463094c026831704623fb47c485ff062e394402482d105fe02a415e84850b961f7c254883f0882138c25c9154846301348a08f831fce090c1d7919505fe0e3c11c823084873e0c7288fe68163013487480b701623f3412f907d04863daa140c03700d1090e12180cf0ff20abc8664243862a033c01b81e103ca07a4853900b01e2))) (q (ReplayFast.packedGroup 6 0xf2c34d80a50615397e0fb87af0a410bd600d82f49cbb0c9c3564e5b90f6226272cc4090a65395e8318377209d38962e58e249cab16f4373833f07a609ca701c6871c05394e31b86e522e5393e7278fb5090e3ec2727c4890916419a726c4590a5d392e1f8882e9c8f1f443084e4589d618ca712c08b010a1a5c7124e439092146a720c07b037538fe233915a9c77174c25749758d2a25d271ac5d7117138ce353867e9c6316742984e2d83960ed2713c07b0379389627584ae92171a444854e1b8b8e16ec4b847ef90fa1fba70cc5c90b1a137270bc2dd05a63f52708cfc705ae434a707c6390c9925d634989749c1b1604705c4f70a39382627a85770a39380e31c82b908ce19aa12fc085004e0064043825f041537b61e38dec9bff205c3b586aa90072224401489b9136205a6fcc81710fa192a6fbc8890cd1313e62789269beb49ec3a442738e2a0ef41394ded85120c325e1c085010e25b65e1896c97b740640f48fde97872f0c80081e91f8125b65ed90708f1703041ef89510f1624cc49388fb0396030c060808712da1a9c1e9908e9a83422c85b81e51fbd313e1e9896c988b00dc03492f311511e2e49980271ada05f40428087188a25a46f6878b189e1cd439b8d409bdb0214043873d0e7e350610887850425313e0458023236a02240438d410dda0f2409d83690e8637a436e85d30cfa313c4a1895112be119c8899143075e425a6f4c085010e173412382109a83249c1ce8914989f25542bf89488edb1db428e4c45810a021c0d481ad0415104e20987b4980318f428d4bf98dc61c2c456887910e61aec3264bdb9ff607b47dd4bc383c607947cd4bc183d23f125dfc5dd126d2ef602980aa967305c4280852f087e15aa57ec70f0d122bde43988cd118d09ce34482b9113e1ff41d9427184e209cc3704af590ae21b43084af381024b02536c665079602a2509c6190bf5279607a84f0937709643a8492b81fe4d2a494c083097e20a2490c25904f9232e09f836e87ff156c1ff84389193039c17880aa918f1be43a448c581e2032a430c31105da099416448318d161dfa415c8c91155207e21a80328fbb017c3ee48118c721942405c489090e3e723fdc6ad0ff31dac4594243848610b23f1cfa5031e3e323efc67f0d2e11f23eec0630acd1f6e07980e51f450b8625c82e108611f4643888a68f9f022418d80ca8f931a5c33c47c5822a47323dfc7550ee51eb602c80328f5702fc05e86a48f370cac3cd92ea857b096c16982bc8f53043c0be47a786820f241b447a590ba234c42d88890cce1ad43a347938572442a3c6d16523651e262e980a504291e0e1bc904c8eff18dc326477d89ea15cc28e47678cb61c7e43488768e3b1c8c38f871d0ec718dc939476182760da23afc5c90a5d055e08481dc82a3055c00d81508eb303a427847578c961d1643d888e8d9f205c3b586ae8ccb03a4055463d9092229a318c5dd0c5716d43084627908621e432586c10a35182e382856e8b4f0d0425245a38e0a0e4a27ec5010a65137e03d81be89bb140429844db86820daa26bc5990a5d129638281710725120e422880088e31ec445344698e0a05c4217c5970ad110a638281710b2215a2213c8590827211428e440b89c21a3424a43f38afe147428d811b08120854259822d09b2184a1c1c5b707050f9e12480ca87bb04f429843d9824a07d20f9c22d03e50f5e2cc862887a31ff43d643ad913e0cf43fe83b6874f4b443854397867a0eda1c5c14906dd08e6457888e840f081c11c837b21dd0e0e27b85b08703021407280ca86fb1cfc3a084a88663014c054432988fe3a1c1fb918a85ff0ca410f82fe86530ca4819822721190ca61128221045240e20e8c0f303a10bfe111822120c10bee93f881e85d3036c06780d91fb10b9e21782e19bde01aa16cc0f30f2d0afe96085a507ad0ab62e68214848737bc034423f809202a2103c23920b9080e087870c83fb043c0ee41fb8d3612c20eac37902c507362cf81758c621cd431540938126080c11e4097822a0772026cd6d02fa15440df402581aa010c249809680070134001802505663db40ba819d215505d61598f6d02fe068c0c681972226414c807810702ee4c1429c8553222a443c26081751fa200dc067806b0ee247ac21683eb08aa44320bac0f124b102de03f822115e90096001804d02ea073406680b701ae036c067802520e643047e18085031a29b481e81fb21650096012817f03aa07f47de8207032e3ff2103d2b903fe013c17f82fd05f6094410686eb0c3507f60bf922d03f907560bf8fe724b207520e6c003016e0734103819d20e5081e0e680b702ea081c001422b8c8237a2103c19d1c19073605b8175000605fc02680f1039a081c84a82550c46068c84b4207840e48b4844420781e202040bf825503460ddc8fa90970ede186484c84bb04524b020e6c04d245a01340018175016e0734078817f03fb09543118a6d0346450a0e6c04d000605d405b81cd245a03c4040817f04aa29b48a081a3031a450c82e86190f0a0dc48a284dd23e9073691681cc83ab065c81141cd94da065c80b40b7809a05d405b8f5d245a08aa0bac003016e3dac0ba819d214d066620083ff0dc105d6001817f016e3dac0d190fb031a412c02681972016041c0bb80f103f90406413842c81630f241b3400f8102) (q (ReplayFast.packedGroup 6 0x46c1ae507d8b6e170c67f5077845a05d2839c5b70b7a3292836c40f0c4d405e1e09016a06b103c423d035108e146a67ac5b70b8616f467a506781ca029a82ec689161d415e43d877ea0a7205c3da887d0fda0d74361864c8a47148c43f504f8b86205a826c4250cb1412e2bf8baa98031b9c60050478782291a81ec5bd150940e638281710ad140d643e8e6ca0530144057440588061012731c8171112398a813c5750afe35a280bc27b1fa940063429000a027103c75e500f878a2b92805c7b510f63af2803c3c1160d342e26780ca9643342c34986911641342e5a886951a1540063448687163d2a5e64385c114fd2a4e54b9001152616fc55350018b82171c66f4a978b8616f42e28a96952b2a5480050039562171c674500198de171c53f4f8999223e245b74ffd8fde0d727fdca8f1e4f3c9c5284ff78d0a31da7f9c6870d0a343a7f6c0e901513fae75e916d1cd53f9e34386851531148e42485229fcb1bd46514fdd873a2f623f8c7f10fe6212439386bd0a4118f631e85229fb322b42ba870a9faf17847234ab58aea2ad27eac7110c721a147e6d1990c99236e38886390d0a236a7e4c45b1d293f1e1d089f29e333c647794fc38df6179c3a54fc19d0e130c2594f0f9e1e2a1a308c61110df21bc3854d618bc23582447c88f10f639b27dec6e30dca2eca7ddc965073a248a7dac311059d3ec61d089ec9f130e745e34f87874227c27c1c39d17953dfe1d089f89ee7141c0194f6f8a46146c1ac851287e7174c45688b5108621c41f94efd9dfa3c327b6cb67039629427b5c5211ed3212443f4f579eae2dfa7b1c5950ac93d7636d86d10ac93d5e1e18a8e9ea713ac3144f4f9cca13dc2bf84269e9711c40fb4f49909214827a3c6370d1637e279dc6f90e8d3ce61e18a8c9e6f0f0c5484f3582be395a732c4f71cc9142e28586e09e6714243704d6b8bce35aa305c50902e6182a798c12502462682797cdbb0bba369a771cee303790e5e1dd83969e5b15d428e8f2b909222d47354f29916a1c2a793c39d14bd3c9644488d10e913c8e37186e7172d3bde2bc8ef69e3b1c3c43988ad1cd53c6611c8e709e2b1d143264f138d06373a788c8ad0e153c3e11a89f49e1b2d9c1df8a509e1706e422b81b49e132dbc1e18a7e9e0f3314782c39d179d3c0e1358319059d28262bc8a089e0310742594eff8d061a146a443ad87761c541d64efd87760f0c5354efb873a2f4a77ccddf0d16372a77bc5e11d913bd62bf85731745397e2e28e5e892f171c24b409381a2024a007c221001d37ae0838dea9183034c4604e178df21962708ce171c210b8606d82e09673164459c40fb844a03ea2a5c6f50a953b361df8ecc9c1b16dc70641d984460762737c6eb1cdd248601d892091770c5446241d5844a07520c9c1931175135e2e484d69d2b174c74a48118d0a2042779c6831cc51d861e487609de30c84151477d8b7a1df2536c0e914d922a606788a892171a5448544a3809e128a3ebc3190fad3bbe26a8eed863a032a775c4cd08fd3ba62c7852e9dcf165c2b34243a66a000400682429c03039470047df8fbe19e2772c6df07293b8e0bd8309037d02b607480ac85cf133c18e86730d450a5e17382969dc306340364edf8776271276ec05502a93b6e61083bf14fd346e1df8a80952b16dc54a4d0d97b63434346868b1a1534365ed8dc90d22346a5edc6830d0e1a14686454b8aea13d42a54a958b8a170c54a4bc197b6422a0f6c1ed178241d276cc5c90a613b5e37f86f50df6377276ac0f501e205d2689c68b1062193431c8d129a2f354c2078d16916f00dc45b4ed38aae472a768ce5b0d5908fe071823e9d9f012c08381a7029d3b362dd91c09d931bc48e887469d8f045c8e64ec5899a17e2761c6970c7e11e433b46a184c60a8a34fc6a10d3d3b0631b876710613afe02980a68fcb48343f2832a8af715dc2bd857d1a893af6348864a9d77174c10a4eb98b9e14d275bc5b709ee146a3e8c7d10c25185e30b85f495e74bac9838af283db07b40f18fbe87331c141cc4eb586fe22c2759c5f110261e82758c25905292ce63828b388fcb1f0c3f24eab80820e92754cf8309163d1a705c5b71c153a9e3b288aa9d4b208c93191a124ca00240b24ea38c721a143264ea18db61b442b548f78dda23da74dc6370c953a6601b92349d2f1bc43a34e958d360294259492b843e24aa749c27b0d26194a173c013000a0b9a748c11b045a06d2747c5b50e953a363458e469d1713d428d4e8980c6017c280856a9d0b1be434588949d0706447a94e8183123d2273fcf53030a3d2a73ec19d032e06347f9478987961e2247bc3c922f1235e47b88d68ea7484c0b443d5831a0f5214bc753052d39ee36d86df04e939e61fb847c83b316a40ec4e77843e03fc0b54917844e4b02202c4050dc123f6112816a91cb164c31487dd09d1236e40b88890ccd216e444885a91af235c472812511b523de48b88f7024623f248bc121023e245a73ac05f02ee009c0654e73915a21e43254e5f81220f1472f4e718de61c2a737c5010e0a1b82736c6390c951e9634185dd0f4a1b0435b866724061d1a3d2c5dd0d061e947324e6b8de21c2a289c6c10a26194224bc3c50d2a024440b8835092d39a638285648eaf1a2c31c87570ccd399e1a2813706d939962da85dd0b55398e31d86669cc3) (ReplayFast.packedGroup 6 0x4a2e1e486dd1d421d841b481331ad924360ac890ca5034a045b15289877a22923cec79d071d4a161de8c32a5070e5408986e0a503378c15c8c6c9e671c14799527d826600ca93dc343068a00ca3c6c6f11cd60f3c3c65249868e49ea5a2c061018a49222a6c5550a9a1b8259ecb4f168a176459e527b869200ca93bc7470df2332a93acc3107a62f5a939c5e11acd48ae920922aa4e31c1428483490dc149be2e8915f006604d4298474d8e9a231c6d085dd1b6938ee0528e3aa4db05c41c7526b82760dba933ce690e0a497e36f8390a4b327fc66c83a117010eb637483aca4af091c0ba4a258df2304a50dcc150e15286650c8a250bce286a515ca2b0bb2288a92acc2107a62f1a929ccaf0bba32ea928c10b021a1b828fcc6f123f1492e2e981faa493017c1f1838ea48f2dcc2f38b70a0fb1a341d34d3ba0fa34ea920d2410aea49042c189ee88eb091c0b88e26865346441948475232d4906641857d13d948ee27b85b722b948e63d481b6a4573244650857713f948a66b6856aa44f39ac7f2870aa44b1bc437b8c1aa4471ea410750cf8b9a106c27591c70a6e140c8678733096612a40ff919702e9433e2e686330c5207fc8cb84aaa167433c859466b856e19aa90ed1f302e9486e51485b9140d486637c8d808cd71194335521796ae09ec5da5215848e18ca908c6390ccd13fe2f384fea41f16dc2e18bdc9df73bec5bd52099a6e16e467352079fba0d9a901c5b7195545fe27b917e8ff71fec73544ff89f613fa8ffc5931c8947ee8fc8cd8a2bb457444f490d8df624343a351f98df61bf45ff51f3817e17f28f7d1ef0b6e16e467451ef9a72170c67e51ed9062332a1d5c4eb0755426627b9098a2d317442984d69945a15f46b4485b90b645a28f2c57923c947a685f8b76a3cb161450e4d278af2349a782cf0516ed300e2db8c029c6304f471851e38aea35ca8f0c57d1469477e20c8534921b24342a451dd8d8a16b28ebc11b23ad476e4d9839f15d147662bc8b70a16742cc4e24b258af215fc592439b87362dfa8ebc4090a6d474e34291d2a387163c26e470389f61c0a7eec285051a00ca7eacfdd17013e0e38291c296bb1a4c3428b5c9c1f47f43bf42db9f062dca16ac6930dca0b54439889f1faa225c43586ad05a6473a16ac2d5112e21e44468e0f05b6473a447c88f239d474e385916d1c1d2d6e2c1857514351f4643c88431c1e1f4428e47038e06057c2ec8b5b0b59474649a88670be13aee0508eba9e2b21ec41847d1823609dc1b6471d89c21f421a7c27706cd0b8e1a7871c85ab18e435682d505c63c548e74b51a0ba2d42882d105170135962ee85e11ac928662ee85e114313c9679291cf8c7219a28e0c3c1161d46de38891991cd946c62de85b51a6537de40b86391bed46be20d910096b72d6c2a451a3899e101474344e589ca4e3280bc6e5202d464e0cc8438a3071b947ea5181881e3adc7b48652a2ff13d464a51798ad215ac26885f8a2e302fc2fd516f8b0627ca8b3c507086a101a8b2c5070dc14586261847ea2bb21342d6515b90b2211475b51598bc23cea8aacd0300a6084a8a5c4671de533d637e874699cb21cc46687468ff31aac3fc8e70965733d466e4b1b96361a543438b2a963733943448b1a9a6313dc4494d03841e084c07280aa873305c41cc4cdf89ee45a266eccdf0b7e16d466e4cdf99be16e46984b498d6e300258ecb490d0e1a2458e4b499a061a545a450d9a1b22dfa753c6e30de618ec7538e70a28b1bdc3798bf0a2831e148bf51398b7a16dc6ca512f8b6a34e260ac6f10dee1bcc60a4ba98c7619a25cdcb9b175217645d24b9b8bc217745cd512b8b7e16d45c3425f8172095412f50b5a16a452c30690b8a16b181430190b4a25342dc8a48607229d449604380850425448e37b86f51791448612a8210a23715e42c289eea22f1c4c3888da6a22b1c4c3888caaa22316fc2da8bdc8737433c5eb839b13f93f067e084b09dd314042e88ee8a21f119c3d2510d8a023ba2882c3c116312c868008b20a1eb43d4344868316bd44062e8813d0b3a14da87fc6f1112943f62f38e96a1f732ec1ce8bcca1f315e47644bdf980616e45ef50f789c2024424a50f59bbe1a3c5ae4e2f812238ba6e4c637106221dc43e916310d222cc79d8e170a7e39c2240c3f709012d6e427885896a32d6c347868b16a12d6e6e4869316b543be02780a6957b17042da8abca1d71afc1ae50e987822c426b0c5dd1ac1438e87185b90b6a341a871cd950b7e33f2870c6c306b9437e65785b5197543661e08b16a1ab013c07380a6a1a7179c2ee8d7097132e242dc8ba694af434c52b85bb174d434e2da85c114a9342668485b50b7e33fa867c39d0742273a684cd090b72365a866d16d0e15431e54185b515090e9e37183a6a18b179c6b450c18b76170465250afa15e32ea68cc6f10de6346285fc3a113e94176342905ca1670e7c5b250af8b822a3a855d0ab153e16fc56650ab8b8e17046834d019a0216fc2e08a98a14f429c63a85c71509429e2df85c114f9340668085c71589428e8518d090b8e2b3a851c5bf0b822a8284dcd350b72338a69dcd3b0b7233aa84cc4fb1649425634988729c87390c43f509189ee13d46b3500fa01e2942823c3c3208d40f62e2903c99ef16dc2e18cf6a1130f0413d919aa10b1a442078c00a103)))) (q (q (ReplayFast.packedGroup 6 0x242c582496fa57625ec2dc896e90c7021404488629327102488648db810a02243998737061920be37288da838f12f472541c5838a071c417498b8e7e44924bbc9951316264c4cb8985221e25da719c0c30182022c0448e32a73f14042c6856a847b079411e539d8ffa4bca866c289239d431e098816f0b2206ea860c7110d0e171c4394d979522231c5444c49a19a39b2561cab10b7a2b32538ca710b7616dc5374a7194e2171461f4a7394e631242e08a7094e716ec2da8a72912b2b0c2e08d968c1312cc257840908ca1d5a300c7210c02182444a4d91a182431a564c4cf08f9039e18680a981ce02a255ecabd159216ec6c8539b878e0a24183489b8dc6226a9cbc3c50b8221ca9c9c59709bd4e360b8938ca723103c736538f8d161ab29c6c59703714e26303821d04814e1e51984e1140d4e0e418865b04ee4e0614982b4a6f30a4c32d4e49916e39228fec39d1791415e21b856a8537096414d46cd86ae0d6482b87b48d9322ac8b188b311061b243668e171e7610942eb85648e7347f432547318e721cc49bc80ca9bdf37bc036537f89420cc29bec221266d4dee15182b49bf318dc6fc51b78d0a46da9bcc5f311c94dde69f8585142128be2bf8583145d4dd6558812314b528c62bf858314614dce6b69371805a0a8a9b7c4ef049618ca515ca19145628d29b6c6fd0e1e0f4c1df8df4a6d71d2493c8ea2a6174c2c7795367866a0c3a925c32724954d962018e86a5071bac1ca92831cde05da9b1c6271e214d8602780aea5934b2401952cf89aa4b3a9afc0d912694d6e39e873f04214c8e991931ca6131404332c70502e215aa307c6f50bb2183a071c5d12611012602480e280a3014433244298a0210a29acce190b92163402b852ea6af174429a535581120c749575353a5f629129a8cd81147a15dc6a9525f8da6497a9a7cccd18560f4c5e8534d819e01aa9a4c31d059d4d1e2e78536a68b18a4079862c920b1b9c2e288729203240c48290ff12014d0e7d28fff03ca40123f4c7bd0fd14d060c4819d03423d6299fc0ff02c94cf613882c8a6770b5c195533980d24c8e991832aa66b086c8194787a43e1e1a999c5991db14b5e089817ca3cf0cfc1da4e81832a08b473e8e808f37096c169879a869700c4017834b0e5544a604082d323cd43b61bd90eca16b42d489442f1a5ae0bc413a532f821e05da8d4c04b23514cb626583fd0871198665e89ff046a2a42323c6610c8d4cae0838178a6532f141ce8b6ca64b05c40de531f82860dba315c5d90c5507ae02c81eb05214c6e93d8033025e0da2796c4f51e594c6634593158dca2fe435a86b31f994c4e0a1859d0a654c460a487a6a61b1b7c36a856893674c344db857f13654c3e5978b4d0b0226fa986c5850b062c9a985c4870d553b467688830a613457c2975307897608a440753038e8214c2980c3cf05260e4297fc88311a14bf6284856aa5f7231c93c8830a4af167c92b52f7877e21ca925c63910fa2224925864ca58b0164868475989361d6242ac8550b5937de3728df69f7709dc187435b90f2210c439865306b614823cbc0ef00ba1e5a702c0890632032a4a9c4bd2589252e1138e04928b03a4261849b0152007c23e491181b201aa46ec77700d1191e32381828f1b1e344a989650af215fc488894b128a1c1446e478d92ca24443c689531f76252c2f0896a9f771c147dd478d80c2017c488839d12460e3c3c6896a87bb17441ee52f583962022718c5d11c614bce19e83bb07694bc632e86a2a5df0c9c15a50ed86f243b2976c40909b2118a46ec0c7073a0e8446e85910bf21f72805c6370d22402a975c155037539763b58e5ca5d31c5419e8764937700ec4dd9332a5c70ce43b2526b8efe45b473847bf8f7e01aa3b6c76d0e15492e81e8277056e0c1a79bcf3717013b0637c8ec0a423029492551cf879249aa823c685242140f634291ce952f40f454b500fa08e403a736c6851cd93ef63878c369d1b1ba47de44ad8dca3a3215fc21b057d12ae256873d09554b861bb8eb0925701fc49550958dca425296fc5b90f694b7637a857d0e154b6e1e3828906cd4b661e38742a5ab0d141b452af81e64aba969c2770ca54b462cd8ed88f5f16ec27b81210a3a1ebc76652cf862e23127f9c07b02e2165c0dd4d1d9fe6377c3468d1c905720ac73552cd8bba2272881c087010a440a965c085011612c2964d2491e654b1e382839aa58705b41ca4927873a249a95fc17120721b7c2d1512b8da61b5408c40e381c602aa5c4d12b171131466288c730b86321295dc5b70b8625c295bc78b0379435e12290d6a56b43ec5ba439ba1660e6a959c6dd0da20e4a939c29f04e948663789218a1a714148e6425f8ba2449409e825e82a7015c0a94d95a1a649cc6ca529d8a0e101a8b2c70522c9456e09e82470b36082c76385309ccb456c7324c518b6e16e46374c378e261c546284c35986a31242dc8c36986b16d42df8c34a24344846a285bf19d144862de85c31a0d440e05c9120a1af473410850d181164a727e5cfcb22063f6c16e90d69f973f2c16982e51fa53f2e7e582d721a14ac658385bd16194ab609d825485970c4416552a986220c5c33c52a584ca0b3294fc10f1ad94a761fb8032a533100c23e52978a6a4a5636f8368a52705dc1ca528da36622745124f238dd23c8a90cced72431) (q (ReplayFast.packedGroup 6 0x3ccc38653d1899e19bc74353cd8c0612ec06f883f279a138a45ecf410c0612ec06f843f117a3e729e7c2e71f2d4c5e30180df03464c5c3bd883f0916180c25d80df117b4c5c3bd883f117a4f36242856c8917037c26c8fa1091612dc271400f801e0c961548f94801f0c947a084b901be3ea426a83170d460bac32e8f9b279a3c7c0658f97010e09740078f8ea79b017c7c6822507a90c9600a8f91064a070c7d084cd01da4f2e18b8fa89d4b3a9421653c9a3421ddc9df53c7a62e3e729e1c18b1f494efe98b93c281bf036c06f93bea78b11347a053c3887e3e729e0c0dd01b24efe7c880151e814ef61558f40a777036499182d105a61f5c7cb5389a3421ddc0375369854e3e4a997c18d1e814a8e0c48f908f7b06347c6470d89a610e21f5c0f1065d0af619084d905560aa41538f411f320ba47c9803b057a3e7c9d787770f7a0fac99784d51f223e9c0ce938887d70c8435342bd8076136421f83eb1f3a19749d787712546205415e8f9705ce3e8424584b707da11ba221c2a91f310fae1909368816f0de47c64015889a3e7c00a8f9b05563e547d482b11f26117c22c83771d623e8c7ce87d309720fac41380b70859005615582b11f2a3e4c12c80151d621f4c4138fa906461e5c05b85e508b23e72101c4431f4500567c983711f2a0dec7c682030e1a06ac7c780f902f61164226845f00fe14e47ce8f9f1f46011c25c83eb020200529dccf8d070e3e6a9d6c2eb1f5139d60bf81871ada3e323d5c5390a8e39d2305c31f1c46387c01681150c163ccc151460b81f200b40ac80870a720c7c03082a306e24ee40b387a12342209c3bb93ad1f3e182c13087ab0cde254c7d053ad810e134c065844d019a4eb29dccf8d032206347d2937d88c23d028d1c55f1f4d181e1ea8f94889f1974167432581163e8422f8fa3089a070c7cf40ed80ba03b406540679f4e113c29f8fa5035a3e4410e918500ee0dc406680671f360e1c7ca882900160a52033c21d00ee05b40bf80cd064a01fc0008f8f00ce161e0f081dc889f3e9c0b8807723d6161c7c88065037e05fc066842d000e0fac0348f9d0eee1ef4303844f1f45181e10e817f0c0e09022c3c7db049606b47d286030a7e325a192c21b105106be33991a280ef017c0bf8371096a06bc7a0832500ee4df47cf84bd0b0e3e847d48f9501160c84065537d82e24df49dbc4451f450c960b8832526fa3e8a192c4b502e2110c7cf84c10c2e3e9a0d7c1af06494ed62228f9ea767132430b432583564ecc7d183251f36111c7cf879706463ea29d9c17126f901de0b893b300ee06fa9d9c7db26fb12e4461c4b71f3e4cb47d04325864a03bc0df4325864a06fa2c3c0b3096a12f47d08fa90116032c18e85871f2d0c967c8816d00be05fc1b880b5096a111c7cf84bd1f423ea404580cb06420c7418b8f951f2e3e6412e88c3064a07840ee8f8ea6e706b498247ad8e561eb2131c0611c46387c98e80691f2600d4131803d00661cac7ce483982fe068c9828fa4838712dc06f808303863e9c10e8607105220e49be41c380ba070c10d82171f363e3c0438fa923aa09820e1c083096e037c414883908c2037c25b8fa526e6070a9bec4b909c64dce22c880aa65f3e64070803b00d61dc48f59185265e3e5412c82951f520dc426a84cf1f4e3e844948953044e088c29c8f8d0f523e3a997cf9901c200ec035877123d612d47d484d5099e3e9c7d0808312a614e42a3853f1f1a3e940d69373265e0e1c7c7937d1f3539d60be8f8c8f2f13043cb8fa6816f14e49d98e75016e3e3273ac543276102de07581ab265e05ec73a8f8f06e20c5c191831d0642117c7cc8f9b1f2e3e547d180e104ba02da9d9c4d51f4e14fc9d8c4611f494ebe06d806aa6cb13349b24797897a12e47d08fa301161e5a9d6c06f1e814e567c687e327294eae8fb8f8e84930bac7cd8221044a3e3c7c681fd04923b12790cf210add4a1629883dd02ad269e4d289a70afe26aa58cd28516314e964f58b6d074231fa3a6c7490de21d32794cf29274a2b929d4c5830b0a34f2713c5971c4d4e9e659857f19114e9679483bd16cd4e8e5e783d3185115765738af107a62c622abc5570aba47129d0cfaf192627fc2c085831b813a0e7418f65031a40fa741c1a31d05411693a8cd89f5f49d47d5d2550afe2f341e98c26969f324c65e857f19b12cc65b18b4f0afe2cc216bc2d705ba0b4c7d742d79f560b5c82253438afe2dd42bf812515094c3e6488a8f024a2dfa975cb07161a15fc58b49b393664c3a95dc5630dc1443e92485a2a0471c142b44f2987820eec5784edf8ba612a2428cedf13c1122e428902309163e8a428c493090e3e822a4c54910a23ca26e2cd171b893f463cc9269117d31160678c449d03013c0aa4e7f80ae0552008d34b1d4a0044216442789ee109c2d54e7d9cfa3a0473f4ce38b8a171c6714fb980324baa6f6c1491bd9392e09285209bdb0f242e89124932f04ec892471d8b7e1c724cac0b904a5184e2708612930713d42ba851c92ff13dc090851c927702140448dec91f7254447d8907127624cc15c895e9277250c04580850112021c0488fd11f72119c0e5893a83db07b49a1497d91da160c4bf497391d6160c4be49378e261c5449b4971930625cc2da8970930716e42df898292f703843cd497591c60e8448a490b92ea) (ReplayFast.packedGroup 6 0x2dc7d380f91f520e1c1c492a3247904ae1f7937c81db02dc7d380ed06323e5c04083131f324f040878f8d063e3e6c11280c901f204ac7c8924d075104ae076810f1f1a032405b8fa7011e3e7c09585390a86284c7d2412b802a3d0407683131f324f040878f8d063e3e6c11283191f2e020405e80b71f4e03e49a5811782fe059c3f140ed816e3e9c0768f8f021e3e3407c8021004e00b408a81171f520e1c26a82a301960dc494782251f36182c8f941179f52043c7c6811702ba057c05b8fa7022a023c7cf80f9070e135449a91a127a5045e9de808f1f3e043c7c685431f4a14e408b80b71f4e045407c802d05b204ac1c6c2191f2218642fb438989aa284a196c4cd0be90b6605b8fa7005e020c0008fa100d2133423e877b0bea121441f9398825748f41b882a2822f02dc7d38115011e3e7c0878f8d0042009c7d182d9098e3e44065821901de3d040c381170a72150c30b8fa4822f023c1218f9e822b008401380cd01be032c2638fa2816f02dc08a8371005a04ac7ca831f054504560958f95016e0c7c0878f8d044e023c7cf854701da3e3c08b811501f200b47118e1f065a4a3c04080831f2e3e8478182a30cea0e2437040b782563e541968f9b011e3e7c07c810f1f1a02dc1138547251e0e1c7d4412b9f5204ac7cc810f1f1a089c0478f9f0a8e03e418b838d070e4a3c1b8837f07ab0f7c7cd412b821e3e34113808f1f3e151c07c93c102563d0400a8f911f520e1c1d4c18926950e1e016808101063e5c7d082bf8ce64d22095d3c1021e3e3411383d481db04ac7d482bf1f2a043c7c6821f004e0c5c1c6838701da0f547a043879f52043c7c6821f00fe023c7cf84b5099e13543c78fa11f4e209c1f88547085904ae0878f8d057e3e541bd8f99070e0afc7ca808f1f3e043c7c68021004e04ac25a84b90f2e032c3ed8f4111623e42095cf9902563e6c9e08fa9021e3e3410f807f011e3e7c07c8021004e4a3c29c85470a863e9c7d284d504c24ecc509846101ed04ae1c393c11f520afc7ca810f1f1a087c03f808f1f3e008401383a9245e4e1409591f10a72151c7cb8fa7089e47cc06543a9811e3e7c0878f8d0042009c25a84b901963e8c07787db1e823ad47c84387a7823ea415f8f95021e07048958f8d011e3e7c0648323063a3e6c7cb837f0256130425c8fa71f4617f4955850925410afe15f832da782110a15fcfa900fe043c7c6821f03820afc49a91a1011e3e7c07c802d06420a8c1b8894b1f4e13549e942bf811e3e7c0878021004e00b425a84c11f523e9c19082a301960d2408c850923e5059e30c82548257023c7cf810f1f1a01fc10f80f9251e150c7d285471f4e48f40bf922f103a04ac1d781e1057e1b2c7c8408fa76e043c7c681671f4e023c0e9c22502d74eb47cd408f805e023c21c81671f4e153c087844d1e821f8c06f85391f1a03e49e4816482cf037c0878f8d044e12ec9e2802f011e10e429c810f1f1a03e40b3816503a64d2a0b3c10f0f79023e0478371021e3e3401680c905460dec7ca408f821e3e3407c808f096a134426584c51f4e3e847d182270106037c947854108923e92047c10f02ce46843bb844d1e820e1c7ca808f1f320cb4089d3c1277d023e0138e231c3e044c189808f02d63e8a1c3c44d1e82059c8d087770f3e1dbc0ec83871f3202cc0894387821e112421f87e3278d076648880050529059e0878f8d03b2089c10c8fa71f2200547a08387021e3e3407c85390a9e1f8c0b341d9821e3e3407c816303b24cba196c4490fc5076600a844b27863e42089c10f1f1a03e401781d9062a0c447cd8f97044a0204089846d24c907660878f8d01f2008401380cb01da03340788f411f22061c10c8163247a074e8d0800111b905ae25b8fa91f423ccc35140b7821e02da089d24309f205aa088c321054610e41b885391ced043e07c802f1c46387c087811102263e3c03f81d307523ea418b8323063a3e647cd8f9727820ebc1968f9f0b4a3e9c3388fa103b212fc918432d83a63ea41908f9506463e6c18e8f9726ba074c7d483211f2a043c7c783231f360c747cb83af04ba0c5c7cc93c10752032403f802f0f964a6c9349265058212f432e832c88db037c9db43b1889a3e7a1d4c1d3017a043c7c78021004e088c1108fa71f3609847d44387805e10e20e9cfa903a61a9a196ce871f41074e0e98f9f03bf134c7d441d3870e3e54497870d1f2e097425a810f1f1e01fc07c8e1d1c423ea426a84cf1f4e3e8411185a907e224d4932878f24020cb493181df0caa195c0ec81d312a611cc23683a9076215143318c4c925f0e347d4470d821e3e3c38682231f4e13547d4470d896a043c7c7807f0f1e077c7d4844f896a00b426984d5099e3e7c7d38fa10b520fc422746718e1a4f4495d45a58abe1c32215c4bb09824edc7cf438d8042009c06680df019613247d143878042009c1c380cd01be032c7d184c91f510e1e9ea8f9f021e3e3c9b883871f36088408881131c46387c1c686e106e201fc7d4842b1f4612e496085a5005a24bc7cb8671269110ae0878f8f26e20e1c7cd93d51f3e3ea4110816d02e601fc0108027255e13247c880cb01de3d040ce89f713de10ac99053d5a6e205cc017870d1f51113e2278472a7a7252c0b1816b1f4e14e42a185fb1f4a18649514f33805e00b4778866f0692))) (q (ReplayFast.packedGroup 6 0x23c0bb817f0016033419380f7049601bc3bd883f0022180c8d28fa6820b15e42bf8c82802310fc7ce932d0915003e07881be8017043c7cf81df001600347a080111f1a089c10c8fa71f22045c0878f9f020a3e5400580111f1a08947cd80630f9e3e5c0078771230a2082008c011021e3e7c03181051f2a023c0be817706e205fc0078771230a47d47cb808901960c747d4400f801a3d0400793c100dd01de0ad8fa4802300447cd800b00ee3e3411393ad1f4d01de0958fa300ee043c7cf81051f2a003c9e0800d1e82154c2af8fa51f4e068c30188bd05b23e8441e84e3087e202a008c00b021e3e7c11282290021002e0958fa300ee043c7cf8063001e04147ca800d1e824f040b38f9703163e7401e815d266e1dc4041800b230a3e8414a84cb0f9e0ddc7cd418b821e10fc7cf416780ee003c9e0808124ca00347a0800f020a3e540958fa3252205747ce810f1f3e10f416c415d807a4eba095c10f276901de0878f9f276e05747d3800f020a3e549e0800d1e8201dc09581671f36043c7cf8063096e3ea47d0808b04c1057600781051f2a4f040068f4100ee04ac0b38f9b021e3e7c03184bb097e3e8c7d48fa106464912095c10f1f3e04ac7d384bb040504ae0878f9f0a9e080c08788c280ef043c7cf808f00ee04ac0bb4077821e3e7c047807702fa04ae2af842b1f4d043e0958425001e04147ca800d1e824f0408784b91f5205747cb8089063a032c02f8f8d0316073c04182e71f41073e4149265266e4a1c3b8929b000a01bc0af8294831708940e98f9a82bb04147ca800d1e82003c25c8fa9084a043c047825d02ba3e6c191818b03a63e34197808701163e3c7d08223042e0fc47d38f9126e61aa416c865d0fb220b416081cf08e5074e11382eb1f4d062e0828f9504ba020425c800d1e82003c9e0808f105249949438771253614e4037829502fe057c0c5415d820a3e5412e8081097200347a0800f2782023c0ae882924ca4a1c3b8929b0a7201bc14a817f06fe062e0bb8f8c82bb12e40068f41001e04147ca93c1011e08947c6815d052a1f4c8c28771122201bc003817f02ee14e4080415d820a0ddc7ca406b80d63e9a082c1050257037c7d1411580764da2082c2bd1f51003e0828fa31f32057400741059f321114007c00f01bf04547d44015855e3e4a007c1051f46037c0078f97011237c400a8f94801f04ac7d08f9f1f460c94007925b104a1dbc92e412b9f3e3e8c25c800d1e82037c082800f011637c414b8f94802b003c0068f4106223c7c19b805f05da3e347c9837b002904167cf800f055e0aa47c98f951f5200347a0803b011e045426a8fa31f4e037c17087ab06e20052007c00d1e82023c70e8e2105523e541578f930076062c7cf86570caa3ea408a82571f460b4406f84b9001e04ac9d78fa70ee21dcc8f59185102a1f0c49083510492133c7d0808307e2254c4dd85450a8e1eac3c886c706e2222408291f503a509263108fa883174edc0aec18b00c600347a082af1f2600ec1548f9504b2023c78f8f97275e1dc48c2829510420dc47c6817d0abe05720e9d03d0b5211ca0e1ce751f21062e268815d9f4e10fc7ce84491f4a003498b8f408257096401d93af04fe1f1c3bc4015853600ec4064011a3463e32006c3b102ba3e3422f8fa3002a3e4406f93b1097208640c5854302560034008412b831604aa0b4d3c10481057600a845f1f4605747c88217275505761d88461002a3e440e18fa10972037c7d2860d034209043db88291f5202049e7412b8432150c752410f9f3e3e5406f84b5011e3ea426784d51f423e9c04183f1021e4b0441492650ede1dc4931842d0f5614fc1b8812b1f49043e047821d044e3e447c68015021e3d044a98825104e1dbc3bd806f07de05fc1244113844e08a49dc406b855211242688e231c3e3e6403584390a72157c2ab8f8d0fc6044c3b8923702ba0a8c1b881d302d105761908fa880d70fd47ce803d07fa3e8426880df00d63ea4190815c809b01347d34319819a01aa136c26d070a0a8a16cd3c1011e4a4494d806f03b205fc3f1824986e235b20b5c77b0ae24f0499693cd1f4e157c0b581679f1a08949ca415d8ee2205425b843f1f3a202c1f6846f25e23ea208ac45b022a3e647d2815d09921a9a0aed3c106460c741908f9b1f2e3e541bb91f5230a1dc422f8f4102b7068c037411589921882087c08f0a7214fc0bb81ad1f4903b63ea86a11f2e3e4c040803b246902de34c830e81673d0405980b501da02dc0458fa1097a4ed2076c0610c0d02de7c88f41016e13a495540b786420c8c7ca8eb51f35023e017808f1f3e02dc25a84c1097a12e47d38fa11f4611f42758ec4816f059c05b8fa71f520e1c08a815d021e3e3407c80ed1f2208641d440ed82ce3ea41c380b71f4e04540ae80ed1f2a023c7cf810f1f1a00840138015259e3d047cc928704922094413876f0ef607640ad806e8493023c7cf802700423ea405b8fa7002a3d040ae8167022a0e1c94384d50196254c1248fa082cf0b640b38fa885b34f049e58f9882cf05740768f95021e3e3407c8323063a3e6c7cb822506fe48fa0aec0b71f4e023c7cf810f1f1a14e42a18fa502ba037c08a8fa30192185a0aec08f1f3e043c7c685431f4a14e405b8fa7071a043c7c680ed1f2a0dec0478f9f021e3e342a18fa50a72) (q (ReplayFast.packedGroup 6 0x12c62889172893b1c5419f88a088df18dc237449b8bae3cea245c277239d11ce3018f3a88df233423788ce88e318dc379868b0d56225c44c846f90f2221c9c1406b8ae601aa236c11f024629fa0eac1d50c861da400e814c889f408c7348173103d112e8df88cd0ffe215c8ee83b48887291c1de8a6a887b0f141df8b0088631b9c31e442ba0323fe47a890051d6a40321f7cf7d09123dea1efce4f20c90f6e04682d720860b9482843d5803a00b40a743b3817a09321d8ccf524f239b21d4c71525ed0e262b6838908c50e4e06e838d875e1e6a1c4c4c308f90e1e9d784b91be5071e04181c6870b0ae405d432d8f6a1aec3254325821a3dca18cc5c9028614c436f85030a0a3f741b54317877e11c476642ed809e3fb2175c5b50bba2bd42d642e181920c5c18887de85b336546e042c180620b24166831d1d850af62bf83a68537138435542978d0a37da13fc3c724f60db2131c4211d71098639a84b284bb0d0409f836a84931adc35985c50825090e1e5820e844f0d047c1421d8de232c2101c24b039907662e281d883bf0d0496d41d98242104a0eac02f003e05320e9c1d3154a047c5c841d38242048c52a418b8af6062c2c185851a49073e04580610642342a0e4c4c3093611fa0e1ca2f26ed06be04584cd0195062e2bd818b1ae1067e275918a831715ec2c08d2c830f17642708cf282d717646c441699ac617846c741679b2635946d5416382c628cc50b85731441058e0b18b5b1419058e2bf8a0882bb0574820818d1ecd05760ce81891eb5056e36986df072504ae7148e2b1e95045e34586370d56396c32541158ee24d32089d3411d0504062048c4881db164426e40df8dda4b6205dc683175102d620d934681670ae419f83d3077a0eca047c57500d501de20492d280d713d420785c30a35019e91181b4809b2b0c2e285c11a89005689c912f1a89004e39a8733095212c407480a680231c4c373923a801f1a6c71d400d8dba1b441c8400b939e27fc1e989e080131a7c35384cf0cf9001e24e8bbc8003001c7c6800b019a00347a08001016a002400787da801300040068011001603dc00493b48023000405a80071f1a002c066800d1e8203d47d1800f8c0e00247cf800d1e8212ec0354009800e3e34005800d097213047d187db1f5202cc7d34001800247540054001800e3e3400580cd001a3d047cd80011f3203c47c8818700123e541bf80108003002c066800d1e82001c7c68f9b044a0004932929b10521dc40048f9506fe0762004c00d1e8204540038f8d1f3608940068f41001603349278001801e3e6c0038f8d001602ec0068f41011e0204041800100123e5c7d080131f2609949628f9d002a1dc491b818d03a9005600580cd001a3d04047815d00d21f6c0e140139f3600347a080071f1a06340068f410012001c7c68225001603341bc804c801f001c7c68f9b044a002c06680bb001a3d040478371001e3e540098081010600247cb8fa104d600547ce92c51f26019c3ed8f91030e0132033c08f01023e5c13580831f42002c05d92c51f2600240008371000e3e3411280cd001a3d0426c82a901ee01343f180670ee248dc47e8539087a3e7c4a58fa70c320cb2033c00d1e820c64005404d82c6484c98e4015802601fc7c7800906e2001c7c68225001600347a0808f002a1f6c7c8858725c900561b880071f1a00347a08015246e06340b14015801a3d043b8815c8027001c7c68225001a3d041b882a90eb63e62007c00705260e3a003c00b001a3d0400380f11f22067400a8f9500264614007837123ea3e5c00388611d623e4a00ac2a9000d003e0478d6d0016001c078800f001a0054005800701e23e4407a8fa3001e14e4066800d1e82023c25c8243043a013200ac1bf0aa63e7a009c7710016001c0788f91019a00347a0819d00dd001e00780071f3e157c7d385531f4a00347a08f99002a3e5400580cd05b21eec41e80131f4612ec30184e3087e202c7ce8fa102d60572009c00f000e3e7c2af8fa70aa63e947cc800d1e82002c0798f91033e08743028168800f037c0078539000e1dc48f580151f2a3ea48c28fa3097210b4009829506e20ddc1ed8f9a800f00347a0800b019a023c00385e31ad9001e0068f411f3200547ca800f0a72002c0668371000e3e9c2a88076800f00347a0800b0982019c10e8f910fb64ebc0ec800702021f4a033c00b019a00347a080df022e3e8a00ac00f0a72002c06680b9001a3d0404780151ada1c141c280671f3e03b43b88263107206747d38f910982044c3ed8117a50e00049d740ed80ce3e7c7cc8015011e35b41c2800f0e0a002c0668e231c3e0a9c7c980ed1f4a4c147d384c1022644a44948f971f4206bc7d440ed801a3d040d193ba80cf00347a08f99001e154c7d281a327764da200ac00f001602f47118e1f02e2019c7cf855b0ac60052033c00f02e205fc0338fa7001602f407683d4821f13048f5843081db130400580cd017a00347a0822901d9019e007800b017a388c70f85590ac200568e282a2801f00540078f9f011e05f40bb817f0016033405f800d1e82037c07b824b00de1dc42fd8066802b023c0be817702fe0dc41548f95001603340068f410023072400a400f8892023c0bb800b001a003c3ed81be801f023c0bb800b001a00440078f98802300347a08fa509b2) (ReplayFast.packedGroup 6 0x17cc30e803f01a2085c06680e901ba3f6a074c2ef01ea3f4c9168fdf075e20ec49980ea819b00042ca80fb0c3a0f2c1e38737019a0eac11f40dd81ba0cac3f4824081a301fc0bf853907960f1c1688fc5128a0bdc180882d218642b485290bd04b6011c1f680cd01a23a040d380f9207e1d743bc40d180fe401407e920d0ea21f02066c1bd037e05bc7404093819a2a4201fc61d0be6175c07d80010b2a17fc0bf853907960f1c01f81b9037a017402580ef02aa009c017810b0196026407487790f3e1fac1e38f231f7a0ee41688f890f2e0ccc04990b101a60caa04cc705240a443a01fc3c71e4602347de81c102fe0f2c3a083b905a205c40b7878b1f121e5c2db84f7012600fc0f481ed084e104c73f8465091a07ec49a403f80be0f2c1e382d1116e3d940d380ef200a032c01f8333118242c2049c4f70b6e079410b80d1047a024c3dc803f082649fc213848d013103ee000859507960f1c39d872f0e6e140470c8429159604c441680fb00be05c42b0878b0696230c3c7827102230c14199881a81f7165456587370852187422981bc81d737c47e740e987c2417c81f854f03ca29ac066c3d314bd000600083cb078e164c70c8839029a041c565843f258e4e7a000cac30b260f2c1e387410e6e0b440a88aa50be6487c074855f01d63ffc810807f000218cc0f69005128a0bdc18082fd105a085c81290112012405480f84bd07e2096c02380dd038a2bca000c3cb243e3ffc02f82d107661874126919507020f8c81580cd1ea22f0400084b9006e088407d83a507264092075c3cb243e0f1c21580eb0396424c088822d090904461e383cb085603ac0e5921f02a21d0439b863303da251417b830105fa41d484b9087210641e406e804504b60444117811d038d04464f189c481d7074c5058125139103a61e5921f078e0544561859301d247541f1824d06460602074c3cb154a487c2f983c702a22b0c2c985390e821cdc16880e90c6608b412680cd01d603945e084851ffe3fe47a88001022200dc806837f1cee48dc08a44858856121408f89e2890b2dcc4e287af16dd10ae57a899f1385044639d872f1ffe3fe48158f510002088401b80fb204a0e4c1d288a9205e12e43c090212486155c1fe8110872712142498e79203d03ee24484b681d30f2c90f83c702a245f40f68085128a0bdc18082fd105a03a421580cb01f60c840c0d02f2142078c86440fb87261ca483a90372116420c83f818101f51ca603f81e301fa40fc85b90c3214a42f485483ed0e510e4e8028fff203240248088393202910ae0a8805d00c2235c2154aa58796164c5524af5823e04845b44acb8a021d7a25bc4b707492b0e1e583c7141117ae4218e0a8b630f3c9ce423394121c3c79183b90bd632bc64889cd186227f42db81cb09ee22f43d784131082212c1178233109a1ecc3f985b10b5a0f6426384bf091a3aaa2f5ca090e1e3c8c1dc86f1074227c44f689e10b6e072c27b81250a3a104c420884b22c621343d987f30b6216b48b58ecd07b2131c2f5848d008203441d24aa58e821cdc537d345049a18b24e6c9cd26ea048408f8b96939b285c4d58125139928be5b388a516c9284e2df85c7159528366de85811ab5282652889a107422a3a4f1c12513d9267e4f18a6f0246267a4f1c125023e278a502c39d186126ee2eb88a525ce22724bfccc30d0a333a4bac0a30299252e501868b140924d69948c7e8f1b1e34744492f888a159a494d3310add24469d18cc691fb122462248dd8d164db2467cd951b59230e0988141006508f610b823c88531724214460b8d22182a2bdc3c30af522f62db897e8c07172c30144278b6e109a458c0d3267519a63418668911f02049af425f9bda097a338c599219d0f662e283d889df1674338420389de080a443c4b90bc921862e791de834f069c8d44847806e4d3241fc59126111d662618758907b018470248398a024d62416c0e926fd2086379907c903f3a5c93b481da37e4a3240ac6851e492036342903485ab1c3c16a480b8b8243da3f8c6e70fe11fbe34288468fc71b8c78e47df8b9a456a27fc6fb09fd1f6e38882d48fa71a448c047cb8b7a3d3a1ecc3c307b11f1e00d8dea8f7b25d44b447bb8de23f921d5c5cb07551ede2e591fe881716fc20547ab8d0a223a3cdc6770cfa134c776479785b632ba3c7c055237108f6068823c86270c4c4624779843e4cfa3adc6d31dc9178e31b85750bc51c362df840f0afe4d8a365c14301d9184e2df86128d8f0c9c26c86ae80d718dc0358f6920251aa6212829324cd1a8e1e988a28d4317841e9874a8c571bcc34983a68bc7178c74541e79012079c3154675874e1c2c35d8e728ce3050420f853285371a3414d46578dce104a184d2d7061214c232ac4170a5d18f609e81be8c33166c1ee46178b76072c8ae460b8b8641b20ecc6e703b1181e090876c8c07167c7a944298b3610a470c8501099a1d7a2fac5950acd178e7b4864a8b4b103c27a81211cbd161e34187fa8af704942e281f08ab71fbc26345539b56072c570455196fa2f541ce8cd48a9f3f5466c454580fa033c74c44f9950e1a2c54644e38c6e3cec97f8e1689bb19f433b831d0d4d13462e7852e87b7020495342d787b60b5c7d644cd8c52450431644cb8ad6041c91444c7867a0eec1ae44bb8bae40e225ac13b037d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc15b8663191a19ec03886a680c732442eb8062808300fc2eb83cb0082324453f81cb0b5a018e42e88d31d2d010601f83c71e4601a47de85d707960ee41688063151a2df40e58617067a04942d684eb10b2217c63e87ed0f66201c8bb869106ba0f641cb80410305018e7de85d709d6018c346868b18ed018e1e583b910e6185c4668e97151d00fe1e380931e4600042b8806302e21c1403485f30bae0f2c39f83b9126630945388c2109ee13ac2748c1f01a230bc8bb868d185a00fc16183cf00e1024e7de85d707960f1c16880930a9d03662e281cb09ee0372049c3b91e461e5c7c4807f1ff616dc27b81cb0b5a216442f87ed0f66201c4528a2f072e2f5c19e812507b21bc41ae8617111601043234069878e01a42a7873700d200042b887410c6608b41e583c70126036206ec85523cd03661dc8c31151e2dfc6578c9117ae072c2bd83d11149024e11685d707960f1c1dc87971f1201fc79385b709ee072c22585ad07a6217c5b287b30af501c633e867b0dba0c841cc4069878e1cdc79180010ae2018c0b887410c66092c2f985d70e7e0ee403483e30702032c0d792b3095e02244a88949128619f427b917712bd01a600085710e821cdc31985f30496024c0b881bb00c61c1406980711e4100fe1dc8c31117230ca000c0010b2a01a4031803e81a315b494c856a80c705c4382806100c603142b583e30dbe0e6201fc0010e6e1d042ca803f0c5218cc2f9824b00d2033c04981710e0a06ec068807101ab15ac069c15b063e1d6a038c43502e201c404c40d182e21c141f1815b089a3c82067c5951596033621f883e81330304924809881272d141e583c7012648b41f19233063e3e0c1a48e811dba0c12049c17107960f1c39d872f256649b4938883d02aa3a0476e801906260c12034c3cb078e1e5c034807f03963fea03fcbbb140a2d9a03ec09314d501a639b80010b2a1d0401f83cb243e05fc39d872f213a01a418182f905e63efc843908301aa22c43f39291050201ec7af40698002165439b83cb243e00fc84e87410c66092c31485f305a241e4034908305de20f484382b520fe03840d882590fca3ffa034c0010b2a0f2c90f90790e6e00fc84e87410c6605fc168825b00d23efc17e908701c21f949918fff03623d7a034c0010b2a1cdc1f083cb243e422c83c83c70e8200fc84e87970c52175c319817f0a720ee416880d50082154403f80111f1238640d881a51ebe40dc034837900cb08943a9403f8796000490f8595078e1cec39783b905a203ec01f8e9d1d3e019417782fd05f2420c7df9079008201f43cb8f890b6e13dc2a7855100fe104c44f83590ffa28ba03fc68b0d06060a03ec59502e201f40de81b9245a012c2d1834902a901f60b881d10fba159c8c792bf098a49c445d84471f71019601f80fb0796000490f8595210e01f41e583c705a2019422f8f5e80cb05c40bf806501b24c8c99281bb20f2074476e8509207101f60008595007e17fc1f083cb243e421c0bf83c700fe1e5c2a7908b02fe0f2c16880cd20ea07448ca81b1213e0bfc81b8fff0bd201f41bc8fbf05760c0483c407d80fa034c19587eb122d033610d80dc80ff0f2c90f90871ebe0364168803706024c8c83c4037a43e421c7df8f5f01a600dc99c403f800216540bf83cb078e1d0439b803f0c5a03340a8807f02e206ac06880cf225a44748938f71045225143cb854f01de3f6a068c0010b2a00fc03f8171019a0f1c06780eb2259033e39b80010e8200fc03f81710f160ccc472407f82a203340008595007e05fc2ff853905a2159c07480d105de0bf417c80cf088e01fa067c11d228501fe0e082ff01f2069c12d81150ef241bc7db8f59019e01fa08ac7990f4249a440988bf022a453a0a8c0cd0002165401f817f0bfe14e40a8856701d248b4068d12d224e034482c40cd8002165401f80cd125e05460b883e081f3446482a80d184460602066c0010b2a1d0439b803f0c5a05fc2ff853907960f1c16880cd128a0bdc18080d1044203e408e81a702a244640c09054834f439c82481818b5212fc759877882a305fc29c825b117e1f64921877920de16a495f8796823b444c872906b04b63f443bc40f98a7205c43c281ab01f23e1488990e501b20e3207cc22101f2036403f902d2232439c12d87e481a3453c8a19107044616a425f85f110ca219c921888f0ef23dd48ca905e819b000439b85950e8200fc31681c102fe17fc29c82d1019a453c11180d120be159c3bc80e90f42450c40981158b5212fc2f840d19fbe05fc0b8878503562f0445b8f74819b000439b85950e8200fc316934502fe14e41e382d1019a034c95f80d1023a04543c281ab01f21e5c2d488b703d240b208ec7790f3e1fac195411581d641ba07ccf8b01d716a43cb40d18e6e00042ca80d304420c9c3a0803f0fba18b49a2817f0a720f1c16880eb02de1e2c0d580f901a2130c922811507d2153c3cb832b0fce498c94882811f163e042f4842c822b00042ca87dd1d0e0b0c182810b85060a2c01940d180021cdc01f80d081f3455c7c2854f0f2e03be2f4854481d700042ca803f02fe14e41e3856701d241ac2a78797125617a48ab40e98e6e0346301856c80ff01fc2d484bf23a103367f787dd257e1e5c2d48ff11fd24d540e78fd310763f3a01fc0fb000216540bf85ff05a2) (q (ReplayFast.packedGroup 6 0x16043d741198e261c545b541158dca1a2c1d441119eda2dca07dc6e5236d03e61e3801716fd03c63ff8857076a1b1444940efa4a6336206ec801100a21143d8885d1c1615ec3028d30802313dc0e587150022104c302831681ab13dc3b640418bd622b201bcbcf0d222f1200bc0010796364407780d50e2a005c01b86e3078e1d0439d872f07720e7406e858f221a470c20b82050f1a01041cd8797124e2f3c52f8bc50262072c348810b0752229c1d688970f620adc0fa808d060a0c9c2a884e10d5d01062c7878d040a443420b91c3083e0e846c887150dc6010450487bd217e27c40a693a50396492408386910b4616c444f40418b1e1e348868041107e2654220932481bb03bc00b83a100020f2c6c880d50e2a00dc37183c701e2037453f8f8913da3224066822d062e1a2c64740dd81e2005c1ce80010796364406a8715006e1b8c1e383b905a213dc2bf80dd0826212c3d980f9045a03ec0668bcf0d162f5207dc23324b103e61e58ecd09f103c600b83a100020f2c6c880d50e2a00dc37183c707720b6c6538c8513e215fc03d8597264a08b4078868b195903c62098e4709e612ea077c00119660004077868b197103be00b80d5006e00041e58d910e2a1b8c1d090fb194a2a144f9831701d7165c03d822d264903560008c27185600dc06a8c210afe309406e8849116a39c206ac3cb002e0f1c3a0873b0e5e0e741d08bbb126224cc02089e0807f14040768591107e230c1fa852e802f03541e38001006e005c5b38b7516e6161411a8ecd0f6621d43188b80802f0f1c00b89c480431d048e1401780020f1c1e58017122a00fa00bc0170042017402f9189036a06f42c88154807f0f1c5b380d500020f1c1e58a57006e1d0439d872f0772165c5ba8b73039603ac0208b6f01ba2104425884d0f6634c40f885d7045a11a4284803e81d703541e38b73039600045ba87150796295c01b86e30e7e0ee45b286f7067e03bc7c484f70afe03742098841109a1ff43b28383076e18d432f8465056e03aa077c3c701aa2dcc0e5871500020f2c52b86e3077208145b68b770d221c9c4038a2f0a9d03762bf8e0a80831404076910d09de105c02088c3249209bc7c140d5878e0f2c52840cd82e2389a01bc00107960f1c06a80dd006e03bc0668a5081df046c0cd80f10afe3fcc4e340cd81de0332078cff3139503be0ca822d006e0f1c06a811b271a2712066c0dd078e000406a80cd16ea2dcc5b781cb09ee0bac5c040eb8cfa2dea01bc3c701aa00dc5b240e9a49200cc3208e6e81cb175c23440d5806e0f2c06a812514be049409189a102363fca06ac0d501bb1d0408d91c281ab0f2c01b811b08da2f1c7f989ec819b0f2c3a083c7019900de3a083c7079600dc066c11b14d62d9c092811f184203b44f04037823600041e583c705a203349a1837107361e5c1ce839f0b2e01ec9c98a5104a603940e580f1006d034e542857f14fd03361b8811b078e1d0406640d19f0e2dca066c39b01da3e2203fc4650cf501c6042830480d32f0c4814063805e007c0aa404b8dba1b6c0b9811880871c1406a403f82e206e4992804b02a90006000857107960f1c39d872f007e20e470c8acb0086018c4988933008201fa031c04307721cdc397873b0e820f1c1e580010ae200fc03483c700e2018c2a74071808600042b8803f1596386441c83cb078e1cec3979271019a0532031c063073a000438483b90e6e1d041e383cb0ae200fc70c811b1596140449184cd124e1e5c52f80710bae072c0698397056e03443d987f31d9a07d4263822d011a09dc088863281a7201c068c8d50e8d01a65658e19107214045478caf12d233644b281cb008213345eb9275137501069388e6f029a0104924404380c60f1c1e5803f1c3220e436e80690085024e2dd89f080e31e5c2dd8a5e80d3009c0608969029a0f8c2528926808701a4320803f000215c43688e8915960fec70c88390066041c0214069807e00042b886d11d122b2c1fd87370e5e1cec3a083c70796386441c850100d2190c0ea827104ce10a4038939f235618cc416811080e310fc565406987f600a4321406387720f1c1e5803f000215c45658b7316fe1b8c52885bb08123ef45bc8b7d1e8e2dda021c43f1d4101061fa883e807f010464283cb14fe0f1c5b780010ae200fc3a087370c520ee42dd86e90e2613642758c8f00c631ba020c0010ae200fc3a08737079629bc000803f0ae21cdc301804302e21cdc3a080010ae218a41e383cb008216dc38986e709b20ee42a8893500c71a346ff40438e6e1d044978628808315c43a0873712a20104472879702e2034c81c40418ae229ba01fc00107960f1c16885d7007e01044f88c850b0632ba020c04116de27b41d08c9080833ef450483b90082010c4f085831861010e27b85b70dce072c2d6885910be1fb442287b3100e018c37885830022271419e812507b20e5c1ae888b0a42010c3234063939a27f40d08ecc808327fc2c18cd8807f175c1e583b900d200fc5488c331962324c0e584eb1902335c3468010807f01a426c85d7007e32bc2758c73195a1a3487f403f879600fc2dd85b714fd00fe01f83c71e463ef42eb83cb0772010436284f7192229fc0e5844b079e018c2d7807110e6233474b40718126324401f85d70e7e0ee403883b7100e235474b407188ca) (ReplayFast.packedGroup 6 0x206e40d8d290afa284240dc5830aea287a40ac5c31535204e34384671cc5201658783bd1851200658883bd18551fae1e181250cad1fa62c28579143d1f9e516857f141d1f9620b85da8887110c1df83c515e11f7e2e38ce0845f08bc6c647dd95aa2d540488d10846728ac1d082328fb3349c69e47b982961ee23e8c5cf084214c429784190c6110862e785030aae18c421085368f9f10b43d347c18f8235cc2c28a228f8315e48f0463d848e18f23a9c7150ea503a638b80e888eb164c23a47b9826e00ca0ecc4f503b1080e8f982028f5f0d2496147ad826a017238ec68d0e391e861e18b768f3f1c3c6fa479b8e92331a3ccc1730b590976146825c8f1f04240a7478d88f2004a3c0c97b0d55181e2c1860681e30efc1e992cd0bba072c07888cc8633166c18c475d8b1a2b2a25bc4f7096d1d6e2e586328ea70ef484a4751857220523a3c5dd1d1d1d160e585bb113e1ff4452473b8b96151a0dcc20f23ee06e2138c271059904ae048812a87170f241c54731839613ec42d8e028e07072c38147298e7a0c3a386c14309b51b1e115869c8d8b0ccc19a80ca8ccf0f1c98f8369051e0a1c36f88610bc9198e05e82528cbf02fc12644938ba214c42828646890f0bdc0c683ef87de3aa424384931e89191e8e682128c8b1b1c74a460f8b6a183a30cc17d037512be1e584ae8943116415a40678562019a1b6c3c902924a52105c29f0065014e2e887df0c3204f42cd8247070618cc02984a11d8e082a181c3d506d9017602e8302846f017411b431f80ba0c7a0c5c05d03150bfe02e82fe84470174111403f80ba00fa074c05d01d10c4e02e831282170174085463180ba230a04cc05d013118b602e879a8633017418c427f80ba09fa192c05d0649113e02e844e8c0b0174922460380ba1eb22f8c05d258917ae02e8dfc8bd3017439840e380ba038a2f2c05d2635177e02e90d08bb7017493745b180ba49ea2d7c05d2491139602e84e48b5b01747ee45a980ba23122bdc05d0f9d158602e88ba87cf01741f340cb80ba032a274c05d09d100ce02e80328aaf01748af45478d36037a2a2c2771d45150e19c836a8a830c9c9c7452382761e22284c6c1202513e62e1840f018e1ad435b8e431d7913363058f10898b09dc08d84da8987174c04d90d6897f160c0ec4483839622f424191e68977014c70044b7893a191475b44af8d36029418644a78ed61a2c92586ac892309dc1b5448d867e1bdc445433188ce0cc20fac09103e9122631b8738890b15d43b6446f8e321aec7398e7084570174115446980ba481a225c71322e9111e20c84d0885b01740a2927c87df0fbc7a1442b8d661af43b6442989ea195a1f8c3bf01b10fb61ed836c87bf13dc0ec43db8dbe3b621ecc6df0a69082e1078a6d04150eb638992de86f30f2c052869b061d0bbe3888ea6818f1a4438640c58b8a0eb2030c14907924a549ab405fa1da416a02ec96512ae256c3798961018e0314030805f00ba25ac35382ef118e0f3c1c7892306f2395a1ebc5c907ad0f4634287d0875f16ec1d443ad8aea3a2a1d2c6e51e8d0e662e083a6872f0ef41df8a4e872741ec1bd9032871b19dc33e831d26790e0e2e885368437086c35543818b8a04844c1437f869212921a5cb25166a15d459343319cda0cae3a2904684672e6c1198ba682eb17f40ba431f8e0a15ac75086d70dbe062a18bc6e50dce352a182c5990b9214da181d15f0a69062e8b292c882c7062c0b143018602151c2a0913a860344f42a1914e85ff230c29942fd89f6321217dcc970aea321a121c2470b9a090a17cc5bb19090bde72783df1f66124c83440838d36067a040c0810106444a179d1c7083613ac30185030206118a177c68b11a2397423742eb8b8615d441042bb894e0cc2140cb6d078629f2137c9fb07422df2112c70f0e2a31b2110cd2b1b7a361c2b98d5a843f36bc6bb85e11ba1086614f82b4831f1a6432082c50cf105960c7938902c9085e10b821f04320894838421784de085c110903a84df4cd481842598faa19e2127c18d030a3d32120cff5032e3d5211ec3c705120dba11cca13153a17046824025910e0bec012423781123bba119cbb10bce2e72117d0c51b65088e31f86411185086e24884870ccd07ee375824e817739c411c80ba83e3400c2e285c3153d07b65d28575173107565a98b5f16c64bec5ab41d38e7a19f20e7c1cf03a627742ba89d483a715dc2c18bfe839f274c5f4857d17e9071e6af85811b81071639e8733242906c62f2803d1bdd06be2e1840f0a46404a0d5c4af1d7e12a20d3c0a50d363f020d2c1a51a1e1a545a941a58d261a4459141958d261a445824183858a19049394181858a09d20a8c07b08c5048e282897481f3167405a40eb858a190413a40dd8ae206e200bc6f90bba46ca008c45f0965000600b80011976005c657801719aa005c0088c9119961d041e587130002364407c86e9077233144c98f46802300442c080f9002e00041e58c31151e27f40e580dd01de34c442f87b301d615ea06ec017186203e41e58a8f039614341e3930f01ba4bcc0009275169d004607c801700020f2c1e382d1002230c40e58a8e8023364427b850d0dd20ee46188a8f261e03747058011072e2104425884d0f661fcc2d683830af6131c2ed85df0cc608dc12d83da823f1a2c729411d846a))) (q (ReplayFast.packedGroup 6 0x268e8e98639189209dc204866a875f17144d14381a2460ebc3858381115927e66718b9e8703210c43c91230e221b8c85989f9178e273c5e48bd109ea0e0431d88a11a520ce405892db04ee25843bf8bce93f31b8c4a2839f0c7627b44f784f5093a27824bfc3272701245e38886e3191e32e44bf891707720af248bc8ab115a1c446478cb90b7a0f4466143afa2461c2c45689f917a642cc5058d290dc62f3c3428bbb075e2f2a1bec4eb09ae1cdc1be936507ad0eb648b8a61075a298a4fcd1230e1622bc45686e321660e7c4a289f90c7623143888a0b134221e43428e6d0812314c4f087b5093a170427984d713e534ae5848a81192e1a249cb4d2992d62682693cf0f1965098e36f826291531ba44544d258dd24ba231ec59b0c7913e62bf84f88c1f15e430748618d163a6a18ac315230d0c5e37183168d9b140c430435b8dd20d6a358c6e90d990fce2de83f2865b1b9419642498d62092215ec5bd05790a5e38882969a37434c942481b90364d42688ca131995342e3458ed0901b170c406480b8d2a202a335c4af0cd64842682ca5f046a2f32425c84b0afe15e45514cfb80ae083267bcb07077a30821b6c14906da45a267ac3d1186533ce671857d19d726841e289b099cf297c1e28ae699c72c241e28a8087a318e41e84cdb97760efc52f4c5393420efc4f04c4d950a0efc6134ab79a36308a556caad13062ada1e8c4f525c60f42622cb13077a30b2619cb07078a29fa607ca7d078a2c12604cb13078a2a2a603cc05099a3b6a602cc1f077e29f2601cc2d077e2a2a5ffc9f9073e2f4a5fac415033d027634d809d26cd2fa6257837906660b3a5f1c05708452f7605c80c1066d2f0e36f85050a0616b41b54bbd92221a4c2ae4adb925a135a53bd2551925224e4498c8e80ef01dc0304a67997215fc64740b394ee2b6c5338a4d01662b825d8cb4b1b7230246df80b318a52b3e06083e291df23bc9b588ea912b22542da85bb159d2aee2da85c115752eae6f689cd08320182532ca650b7630125d4ca870b76329a5d3c7b90b5a0dba131c3430f72098c2d84ba5873e27e2592c5bd180529a61cf89ec8ff72c944f6478197de241453246698dee1c2c459876b115a22348e9863911461fec33483d30f01073e1cf81ce897f1b8c43988ad1cd60e9c35b86f713be2fdc25f8a68973f320c4828a80973b171454042fd85fa320a3cdc9110f352c2e2d88b0a93a3448c1d344138dc61ed443d8873115a1c2c35a86b70dee2e745e39013082627440908a60973b1bdc35b8bef13ae12fc5324a0b9bda282a496c41f082e1ee42ab933291f323e42e0892c973716cc4b8852f0a6e140c3dc4b6ba1d22de25b4d00716dd2d6e8e08b76968b30a41df8a86966b47946b44b278b3e12d612384b4964b15fc8b74b1d975616f45c94a01940215f466d4b1b9716170c5c94b0b8bca00b423448678b6e219a57dc1431c312bd60bc932b0a0a3b6230bc4fb0bce185a579c33922e5268e2e189a292b7256c6494af1972615d45cf4aed96e215d45b74ac782362aae2cf84de954315d46be4a1f943e16f42e28ac6943f34fc2e08aaa902b287c671881491ab23545504aeb824a260a56acc070b822992565c3bf0e892b0e5f7857517f92ad66a485751aed2ace5bc83c315112a9e0df810703792a963d08a869543339c2e38aae953b163c27e4a9b8f720da254cc41f00aa14da02ec5570caa0534019841700b919562ce85310b3a1954318422f9ac208ba53ac7d5060d0bee17d857f23c529c66518575192529b62338b0a949733dc67085b91a6522fe45f8bee92eb46c465947df92ea1f7a517c6b70dee1bcc8a28a2f17c528c62078c8a8fb3409c3ec4a2fa10a30320b4c1690bba35aa516c08f1935288e645858313ed1f7e3ef8aa8943f338c5554111822228ba472c8e5150d285650a8a4b077e2bea50ac3c5077a29d2509cbd1073a2de2508d04b17251f9e9d487e6941f0ef46134a0b82920f240308a0586d2280e20f84170b6127c6859807b236a04f42ce8e3113c7141430c496592ca273a4eac39f13a7483c5e349cd938e0a34142842c93973e242de92b4896b01ec25a49c98dbe0d1491449c7879202c41b781450b6110b61e485b1085a0da24e1cbbb077a2b9a4ddc9bb1566170c55049bb8b8a171c675499f92f60e7c4c9c9a10b8a27b24bdca5f0b8a2f1a4bac5c50b862a624b5c39f14bd256e4ad8b0692cb27e44d880b313c125864b08aeb0d0a2bb24b0c6890d26303a4adcc2101663232181c3430605255e2e38a5092a331dc2e38a86928b0e7c4fb43b7867e0ae40e583b6925f24bc5ea493192622a742dc8abe9263171c2dd8cfa925f0e7c4fd45538aa631aa495c5910a02173c22389238c6203b248bc5c70b762f72481c8c5179d23961e28b0e91af2c541de8c2e8fd717143f548d58b8a170c54e48d38d7a146a462c39f13e9230e1ce8b76918316dc65348bf8b6e301245dc049042922de928814e8beb05c42fa48b18aae14ba454c3c32181229663e86951629224e2ba8c9e911f28c46a18585142921d62ab885c90cf170c67d4865817a0324278485f9f622dba42ec63125a1216e58583c5150521662cb905685f7351c2bc8d2e820b041417d4855963a15fc58d484b956a2a9a41ed32d095520ee05f8252905b27dc1d08b78904326a450180911371) (q (ReplayFast.packedGroup 6 0x22d476d857f189922d60a1823c90e320cc8538871073a4ca44618b7308ce20ba438c833073a3c32419c093219a024c05d91b503de150e95a857f1f11122e1d38cdd0dc621cc15e85c318e907be38886f7012607bc2a18b51091632cc63b85bf100a0e9a245c6f70916429c221840a89171bdc24591d28a871bdc41990a7081620cc05d81ef01262d1437b870b115a474c13b8c070b22150a419c1ef219a024a0f7c1ef0dee4ad44618f89018e4ca20f7c0bb0dee024c8da90a703de102e38886e30e160e9c45687fd1fcd07be04980bb236a1bdc140870b115a22d44198871073a4ad416d8a5116fa119c30981ef0815148e1238522901b35342ba8d7a8a870f1c371814314c2268a24ec5c90b36050c6f682470792085410783ed009248e2177cd8d0b762b120f3cded02861b341318760802713ac2cd85c90a6e050409e807b08c60bcc9968012822b16dc54140bb81761c4437b81e7101a045464c8a87191213d42ba85c5197e330c34182ef074e0ce496d88e486eb210c37184f51306228408d8542822b20340f3811501761bdc04986e312fe0dd424e88ad0e1615d45408b09193e17143ed449d8c721a1438889f913c213d41dc849d120a29aa1bac6390d0a1bdc3718c83191e2c1c64587db152a167c03d84eb13c6221445686590cb61c2c212853d06ea118c204817c93c72234698497f8c721a1438880930dc60f1c4bf89e1115a1c2c2ba8a8125b6171455b8339096203ea4f0c6850e220d3c27a8ab7173d25fe1e386390d0a1b8c6478289191601ec4f08885112e196c4bf86ac93c30bf41a7c6390e2221e44508ea306720d3a4d8d32d08c524ce2538c8e85fb45fc17e480d83ce045437b80930dc6166c2e481430a6214dc27986df08120da41e38b51101a0cfc0be89590631203649983188fdf0a1c13f41e7822a02ec04981e7073a230c7c48a5116e213d42e285750fde2034204859f00f624d42e584eb08c64cb42a884a90fb61a6c57241e783ce230a48bc59b13c63b620f3c0930c721a141ce80bb14a204542e4859b0e223c340f38409083603ec2e3932883cf0e7452886f70dc614bc16d84f30b762f548b9417d8e2218e439c41158176079c37b871101261b8c0be8105152e1c2c45688ab022a2d444d88d2a822b041438588ad152e245c64c8c9f1502045461149178e1622b44218a970e221b8c48b868310e608f408d89831db526c643983b919ea23920bec1430b3a08f4720830902fa1d043e38e668ffb1c4443990c11fed079e05d839d256a29443fe8551073a2dc437b870b115a215c45a88710e22170434183a703ce0b6a4d1c6390e2221e44508e6d09e639623fed1d916e902ee04980bb0d13091c2cf854580f63b8a029c73700a50fb6182892d050e0fb2080c27706f102ee37b87fd01761c4404986e3190e325c95a84f502760f241b4836f047a0ce413b8cb516a232cc31d8e0e81771ff408286f701261c2c4568879108604044d887110dee0f4415e8685017641721e8cf8919120f242a2836e82031bdc3fe81050e1622b44468879012604044f086891d46268c13b91cf1e51040637b87fd020a1c2c456810112ca3262080c0930ffa27bc39283b90dee041438588ad108622ac1ce87110dc61df408d868907a204024f7cf89027608f467b49ed941e2c324f0c8431363046c09d839d16de1df45b8496598e2182c64147fd812604f43fe857107ba141403d861891c73c44880840910f2215c73688e28ffb024c09e86f70e1622b442b87fd0706102462488e3a35e31dc6598c991c7e329a3fec59d01251a2640280bb847a230a049cbff0126273c04980bb0b062f1c05d85850afa024c5e48bcd179e1d741028409178a0cc45e540938ffa0e7c4d0809313da17144f789b10d1233ac05d89f50c721c4437187b501f6144424689e08ffb0e7c04989ef017615c491588e313fe42cc4e6801f14c602c413b89f51d4621dc3fe896481270e7c4fa89ef073e26c405d857121660db44d080930fb624ba4f7cbd9073e27bc37189a113da27d42e2868513c24db44ff49ef873e238c4f790b3017615c496d86df14061d7a4f7c39f216602ec47189f30af227bc96d8ce304792f6605d857121660db4915839f11c64b6c11e814514c52f5619d8d2897a31b043b6407780ee0e2a5d2c30d1f6a0c3a236cf3108da27b20fac8e5150e2c3c4a881f518ed191674a85df001d04065b88b6d011e2dba05dc10101762f4a1bcc64506f102ee0808ba515ce2f545e880bb17752e9608082d1143622cc455876b22c624945ea8ba517b118ae5738bcd178e2f445e785bd0c55005e5f68bf117ee005c5f54ba58d06161c4518e97260e1aaa080c1011749350e6378467190934c65838c8f19160e146104d2f93620e845724d29867e2d9a080c101073e251449789b113c202ee15c80ba94d323945a88905150d27ae3f189fe8a1b0af463a4399960a0ef460f4101918a04041cc86850a1a1bdc371870b115a0e7c4cf8d29075227821ccd0b302020a2437b839f25b60d0c5f484cd13d504060808a688703086c6474101a16634bc38886f707022d441cf88c51a6234a4675839902021d721ccc39913e534c60808060876f32941db8c269a5f0e041cf92db047a238c671c14b0b1e298e36a89c9086a16c24d1c68513450e061c08bd307022e92530c33906cd) (ReplayFast.packedGroup 6 0x28bc1d340378092024c01b80bb19b622d438886e30382205c4448bc5179e2b9c5dd8e03179508ee5e68bc5179e13e45e340bb8092024c5e280bb179d0706342868717c100de024871101261b8c5e28037179e2d9405d8a5f0786205c4448bcb08ce411a05dcbcd09f22f1c8da8bc9224615e44714049817633041ad8b51009208ec049832d00ee32340e08c09151644546168905119a332466983d3118d0dce3bf8cc8838302ec049823b009201dc64685cb048e04ec1e4820f0382480c05d8c2d222a0d6c6228b130dc61c9c403928919a50cb605d8cc106b62c4c37b8cb7065a32342de857f0e1622b43a98c2c865b02ec660835b16a2012411d81f3812601de0a180f8809302ec63d823b06b61bdc04986e300ee07cc64685c3081e13342ba8c9d009230246648e9b222a466218cc8ad115e21e419641f38176257c18c809280ef2c4c37b86e3196e16fc0638c8d0286311488a8c2d0e4e205c1d387b310fa15e403b8c9d15164e4c6558091039607ca1adc0bb06e608ec1f9835b01261b8c4af8a8b1982334c616848d191a171446e8cce891b050c2cd92d1091a0074210448d8286166c96886cd0fde10821f9c0bb04760dcc1ad86f701261b8c6608cb71806445461683f3191a15fc15e870b115a32ac42184b687e7257c0a186668753175c83b437386b602ec5458c7b0b8e024c6608373075208ec57d8c8d081e332488a8c03074a333a1f6c64b0d8214821d4c373017631ec660869106b62a2c2e3895f0126327411d83a9191a103c2f18cc887530f1c2cd814307d90dce05d8c7b19821bdc0498cb7018e323445a823a86b7024c866823a865314241ad423b81763bea0f7c5750999072627a83f2836f0224042830c817707bc04980bb036e0dcc20587110dee072411d83a9065229a4466879a8653172c049859508862d44246873f0e6e13ac3198629049617cc19481ab014e007c743448d822a18e438886e323060e9c13b848d15e60d9a1d4c95b100634c211dc1c903de2d4404980bb036e0dcc20587110dee2a5c221823b074e4bac3ed8a66869f32d42bf8c8a8477322415e8cb283930dcc1e481b70ba6024c09d912501761d8436e8345139a174c2cb807b082a10d4231929d0392191a0f7c093017606dc1b990cd0d36000420586e303de08ec6618a87198e1a0c2e2936d185108ee0498373017606dc20580010d3643340f7823b022b171408a423b86e6024c0db80bb0002433434d83a90dee102c0f784eb09a218e438886e3069e1234253879110fa08ea268c33925b508ee31c85cb0d3600043888ea31cda09dc204836709521b7c19c86d508ca46b411d85d71ec5129e31c8711094e309419f8790891b13dc2888c2515060efc07d434f8d0a0d3a0f7c6f703de324c46892550e910ea604980bb036e0dcc866840b0e221bdc54b83a919864e9c5a28683074d0ea604980bb036e0dcc205869b219a2a5c26887110d0a18e41d486e30afe32e465a8c4d184e0e943da851109190ea634280010dee0d3e371870b115a0ea41a744a7894e32b21d4c8ad09ee0ea2268c0010e221b8c6448c8f1dfe3b6c253881687532a0c1d48c248817173c3654101881204021b9c1b701760dcc205839d0aa2230c2a78ae514a20b542e2820516dd102e05d8093236a0dcc82e86f70dc60e742a888c31f12153c572866905aa2f5428a850f02f90dce0db869b0176000438886f70dc60e742a888c30c72153c25388d10e920dcc3c882051f1213dc5b943818b22140426842ad89d618220f7c933191106de05d81ef0c1a024c1c0804908162c8457d87110dc606dc40b887d106a20cc42a8c77160a0b5464041b7981e216c2338c33181e2244472840f0ead01262ca82470b9a04ec1e482ad041e01248fb81b690ab1c449c88ca7102632fa419cc891a8620ba205c09315f62a521c0c85510660e0438886f701261b8c5ed90cd152a102c43987b5102e225c466887b11124b6c41a83390f3618e407d91730a22086c6374855870220cc6288bdb0e221b8c1ce87b516de2db45bb887b272120ce42a8b45180a21541c08edb081e4e4443b916310d61bdc419874906624c9a42ac093219a183241acc8f19864e4463e48339962335c8a58ccc8c1b24d41c0860d11851ff626c92568c1b3e241e8c2db081e0cc21c0c38103de02ec3ae8409012646d457d83d0892b171c2dc8a8287a30e7499488c314a2171c07d438183de02ec3ae8409012646d457d828107022a921dbcf3916f90e061ce8b7d0eae119c16d41ef83de1ff41e88443214e40041db838118ea21c4643438183de0edc3fe900107a2429c22187110dc615fc439881718de225c44493a70c720e0407d43b78ffa40041e890a7012602ec0f78443092a2a1458687110dc61c9c40383b6892b40042b887110dc60e7439388170f6620d424a81430d9613f43a088fb140912568008a5116da2b940488495081203ec5bb44958ae213f408d8b7303ee119c306849487a307bc3fe8093017646d4419885507a2321c63a85c3106621c638886e30f6a21ec9c893a687a31c44371857f0a8631bc09d85bf0f6a21ec1e8483399ee15fc4f647fd92fe21c441980bb000207bc38886f70dc6429c4d180d3274e1ff4342863901f6460c44b88170f6a09dc44483670672222c288838118dd268e45a809292ff21c441981ef0126)))) (q (q (ReplayFast.packedGroup 6 0x5a60b48da30bb2360a3c2c1691b6d1c0e56f8d5b1b5231a4521811d1b791abe340863b16a119ee34786931b9d161e3e287910f350b666ca82d9119e17646c544ff82c616840558b2b1f961fbc3c240b3a22a2d440598397215e19ec38184ff0d5902ce88a8a1b0d5e22b455e88950ffe161c5d885c101651c0e56f8d87148630646348dbd0e0636a23f7d12323b61db427a909916651f865af8ddf18d236f460c8d5b1caa37923e5c6d50dbe24a23e2c7830f521a2c59f8b4716aa2ca43e58b528f532d845a58b2d084e2d023cdc9ad133a26bc4db89b501e227023c8c68f0d2628da3c2cb63169a2d0c2138b2e8f071a3c3498ad11b5e31646a4811d1b311abe4e8889118123c6450a428f91721f0211dd0ab0476428c3518a72830f3ef4147839702d613fc357938702ba0b644678d95030d13fe44b8899212a213c6bc8dd31b36304427f8a38851f286c4e888b3112223943b5938e850f271c143828f08591e0636a86df0bf215ba1d8cc0b1b7637041d88db0887b1e1479044278bba109a1cbc397087a29e2344cad31b36316c5658c108c1b378c60b8c091e5e1832338c671182d08e611c8891074d06a62b781a90ac905963c292d51ad903fe07f81648d0f47349ad42d79cf213720afc15f05ad19ae287808b07ee19aa338d1151bc6372c56e8c670ce2369a0b5ca4302d60572341ca211452179c522467ba15e26fc5a18aef16022d3459d8703149d19c63728aca8cd716c454d4669a52a14ca333c08b08f22c2a174c2e900dd18ee0048678863b0c74164462b8cf219ec045822a8c37186c3f0437b8c560dec1bb905e8c571e0c878460d95ba356463380d91b4d18261df86168a8700bc00f814e8a4708341b7432b86563a8a287c05700b20dba0b5cd871b52179c6f2416782d6059a284c6dd080d13464d589dd26da27a225bca451b8208d457144b19466057c60542b985722cba253c5c50b6e2b021f8cad318b630441f88d9a82cf35bc6df85e702cd05ae6b2816b02cd12761b3836900aa4632241c3bf090512562e28715077e195a248ccfb06dd06be31b81ae891b28042e389a50afa2a8a205cd370b762aba1f9c86724110f4631d8f3b0a7e19621bac3751911079e03d84eb03cd0eb654885bb19610e0664a857519090df6677857519c10dd62ba8c9886b7125463985bb14f90be617c8a550b6e294a17cc5c50b762e4216aca5d0b8a2e62156c2f914fd09265ce8c82841f230464441f388360df20e5ca870396329a0e0c249074d037663a840f190d024e37a8579074d01263fd85850b06321a009c04900262f4a01bc11b0ed9004e01b81c10026024c06e804903e625ec2ca84b481bb024c0248037002607040f9897b0126012401b8013038207cc45f81c1079200dc049912301b907ce2d987210e4a1b8c2cd81430a6e10240f98a651cda21ec07c83ac83e72bec338849c8383004c0248093038207cc7c485b705b507ce8da8a5f0b8e081499441c1802600dc024809303823e242e2868914bd07064f881b994be16ec16d4077978a171c52f401380922f3c01b809303e6004c38880490d0a18e40dc80fb2306102413b80770382083c1098339182a098e37184b1074d084e1b3836b0e7e1cdc09f819f1c020eaa107cae917ee0b545f941c1a30609dc07d86e30d0a1c4444f8639078e0d9c19c8bc707e61444384876480ef06e437186850e22205c43e8013009201da0dcc1c103e600dc02480930772336c2ca82470b9a04ec0dc41c183e6004c388804901261b8c89181c117fa2fbc56184f50e163034456863b11420dd419c82890ec225846738780838307040f9912300261c440248685041e0e9c5e385751791083e89180370092024c37183b904262f1c5e489e11fb107060248bcf009207040f99123002600dc38880930dc6083c40b887d00ed083e1dc8cdb01bb091c2e6813b239e083c13b87a901ba474a109c523138507ce78286390d0a004c7c480370e22012404986e303e64ca4109859504c603ec4398409110a13ac03d8a1308c61bcc8264263806e172c7828049065a3ca434d80a5055a1542109c6850e222f2437a8575074e1a2419641f387a23c1203bcbc527222f1a009c0370126004c0a18afb00f6245a009c03701260124782807726520124049803713e20cb42e4859b01f610243ae84eb002601ec0f3c4630d364cb425440779e0a27c4196859b0dc603ec204875d0ebe2f2427982db22ee179c2a74037806e0124049821303ce01dc1ad41e783e601240f38b250701079e10981f3006e0124049840b0286448c36681e715aa23e48e982630921084e0f980370092024c4e592b50b8246bc52f41f38e2207cc109804913860d6c315438180922f1a109c049179a024c0248037070207cc1098bc7078e15fc5e783f38e221a148c183a704ee1adc1b7811b0cad084e66d83c7014a04ec2e987610f8a084a0f9c38103e600da1c0c3810e223c1495a8f890d0a0fcc1c08543006e012424688ad1ce2284a1c0c03700924ad41c08579094d0e067828685006e01243888093096e03ec1d384090dea0e045e444b7806e012424688ad0e161bd4253c2051791123644688790e462f3c79486391cda3a8c20482770cd60cb21f9c2bd0de6284a1adcbcd0afe2f1a196cb650786297a01bc049006e08ee8888bde806f012401b823a8177) (q (ReplayFast.packedGroup 6 0x4c47941758b3217242978adb08a2030c0ba428f8db638cc2ab423f8dda197c11f892d0172093211fc5990ebe1b5c36d8557232638cc30d846284771664280875d15b610fc05c878b09963a8412681130dde38cc00588ef11e905ae31b895a82bb02cc158816b01660a34144828504760da409b825107c2110c0ae87b90aae111c20b90290f8a2e6c0ab8fbd047e05e42fb811300161e6c5158821212a44d484690b91eee4184466866101ae00f444e83e4847f105c297873d088e10d423184cb10ca1b4416484071116458211dc36302ba280c334416b88c2163c11f83690a52149409b857101660574144844307c20da4995874f04a20a3413b86ed0e0e0a3c4738fbd0bee004c87a8671208a05ac85781d50fb608ea147d0290eea1d0c36386e0847f08fc501845702b908fe05982890b1e0d140bc83630dbe094494b8eb90b663ef43e284430ae2118473e88d881670d9c73386df0daa0d0c0598547047e172426b8adb0172030c46d824d14de18cc2fe843b245108fe1b78367029602cc4af932b0a8e1b7c8e3828f047e116415987290a5d0a3e12886df238e0f841a1815d0226280c0058c5311d22e6c5158905051e27f22a3c36706861b7c2a384d715b602e4060845911f5151e1b380b306de151c36f91c70daa0d0c3e2894a92bf1b5436f8a630f1645e24a5c251238e052c057844307c2113422c845f0566132c5cd932b02ae17dc2fd90b5053212c43e0828f0d5e2862258c5f71ae20b6425890608d5f15f464b4299a1b63f7c88e8d41053117ee0059045129615f41cf858517f5151e12886df238e052c05783e102ba298c4b081570bee28ac005908d21723f840f289a082bb0f840ae40b386ce0dbc2cc858f0a524cac059825107c21b643a780df0a8e1a0434c8013208a42ac230869f0fb23c6c268c4d1148902ce23080b2847709446938db11ba635e47568fd681670dbc2c7932b0a5616641b383430dba052c11d80b9017a45c43dc82c90d5e15c41a186dd0dbe11241518407056a119419380b284771bb41b386d906de14a42cc874f0e861a040a580a70886163c99582510a5615c41f083430dba1b7c22488fb018203243dc85fb080e11940598327056a1f5c11d87d912bd08ee822894b030f239c00940b3888609441f080b30b6208ec4a581870fb21e6a4b5c7c71ad9252e7de904506b6274249fc9db13b2275c97d89de927335641398c4291d3252c3468691146d1da6345869117ca34841e98c38841b1bb4106814f014e0d8c08687690eea1b82473c7171bf520867de8821143a26a44f38a3b144e38dc30b48e1890e31fa1edc3db06d1237e46f905f031a3dd246fc19103463d5246cc9d113f905763c580c304a217e446c87d902ba313c49c8bbf127d236646f88e911ea238446c80f111cd1e8e3c58085010e39f4005896d11b106767ba819d216d1e5600990ab13d2277419f87878026002c4df89e91472290437282728eeb0f843ba87870f461e540f2807c92c3379c089495f8f3628ac70891088fb31f640ce81891ea91f6681d818d1ec116c62d882c10fb1256e3728fcc918b35044d0478d947223144eb44198e2e10643c681fa92670dec4e749318016241248bc96b151d24162fb8a2b229d23ee19b937a91f33a8c4188dd48e6329044d58a21145227a451c8a070e6226fa472d0910cad238e21c8462823b1a3c34589b915f22ca459f8b47023a29223c1c7830f21212e4de8a4d15fe2cb45a5811d16811f6636e888d0b610f16389871518950d2e8c1919b1a261dfc2078d4e85f7212c17d87d906960f14387919c911718fc446867d0c760ff41fb886508c508e63e29123111608e246eca7505692356164863a890736b460e84831abd230e95e802291231f1444889312336263a445c70b074e22b443c888a8d3b230c522461b89d61a7430d48cf90361fea461c74b0dfa289206cc891117231ac5708dab1aba036460d48c1a3f21d2a2d2cd8b1a46374c6af85a515c520563ef88d5102a4bec4dd48bf872e26ac3418a2913ba285c06c89e889072b8c2418c6c916b164c53147d39b5a348c6e987d31abd22961588462913338cc0c5484f8cf60c5c00a874d119a21e44218873109e0ef463448958c7e18ac8cf86a6911b11e4118488b91ca20c450a48899466228c51a467f8c7e19fa436c46508f221b46de8d5b1b9e347c6d48de5081e3992436c85b084e184c43688791086213a213cd2319fa109c674485b9a8a341c6d881af1b69213e3fd884f106228e2427c7fb1062366c6d88e0d1a951ea65958fbd143602ec456887910861ea4451884f16aa0ef462e47a98f52216c1de877f18bd160651e8d530b0236d2438c1c71489219e5068a4290b735247058d9887bf0c5c38783df118e4bec4668db1272e2b4a1efcad7147a354c6d083c507bd20ce56f8dd91b5237946de83c50df21d1a401ca97182a286c45688791086200c451884f10663532427c68b109d200e50d88ad10f2228c4018dd10d262d8242acd1f1b9e37640d78d5a909f20c43268bd11aa920d62078d5a9067382c6ce48039bb61dfc6e84017802e34fc9668d348e6b223c521445d8e6a1ccc728845d08ae12ca3fdcda11c16354a3f7c4bf0fc61c5462e47c5914a1a3c346868b163d01fe03f8b508d131a246e945d99f7a2a5c44884bf0e0501fe340807f0b0d) (ReplayFast.packedGroup 6 0xf847ef81e50fba1bc46fa41e59f7a07942188e0b081e31ca0f2cfbd178e1bdc1d341b383663eac5a741b39f7a0c5c43988ad1ce24d3a05bc36700fe0dbc09f811b00d215c40d98597016d073e72a8dca816f1b7436a83390db21b7c221831704e601348228225016e025c87a88e5039d02de8228225009a0c5c22183e1015e1f143938807016e0b642fb8fe1118242e40f28ae284e71b7436a86d90dbe110c0099123012e2a4c3e28fbd074d077662d827316a5073e49c8b2e816f0ed461840978dda199c34b838c80d3110c1f0807f02864c7c1b48285068a02dc8228069174e1b3481490ab034a025c0e78591082e19a20e7c2d90bee3c5c846901b1fc207a455c8ae31f862b02034c99500d102de03f8143263e0a14009859d06d21b7436a86d90dbe1bb429886690e7a19ac1c640b38e1e2fe40ee407f80fe02cc05b92db051208f424885230a860c5c02780730106073c62988e9071208944f489dd148a26ac3a28a288713020c0098699071248ac4748c53152a27aa0e7c07f016602dc1448491047a148c027808300e6150c96d83e1039e41142ae932b11be1f6432f862308fa23822aec3450b2635b446f41cf80fe02cc05b8289092208f4291804f010601cc2a1811b25b60f84009869907124cac2ae88df12222a5491581ce8abb01fc05b823d25b602cc14484910a86148c039804f0106004c34c838926561b641f0861b0fb22a542ae461b8c4a187c06f455d80fe02dc009869925b615c411e80b3051212442a1852300e6013c0418389023624440e7c76900fa073c9a78edb035e30121c4c6dd0daa164c4e4843706070e2426e40b7860602dc2ae45a58b4a267c50b85c51355169622189fd245627ec98c878c8abb002c13b84bf897e151e5218a3d26a628e225fc93f125e11763c6894525f627fa05bc30304ee0f8405980b70a8e12fc22e8013122e1714648445d8b4a1ca42d985a500fe02cc376861b03e2239c22e855c8c3702cc4cf44bf81660c0c13b80b70a8e0c5c22184bf002643d488b8873119a48ac88b861b23f21d2230dcd8b1abe076457145a58f8e05e225fc0b300fe0f8418180b704ee0a342a3861b062e110c15884bf045a059483388df0ae211543638649044a07542d28735a3f237d2324d12317f21fba30dc28d0dda1f142e58e2511ce16c424e82b10abb12fc31288de8a8f110c03e855d12224114349922b0a8e1c6c2e292550c91151e98c8546816f02cc181828d04ee0f8403f8593016e186c394c2b111bd064634f91510322418a30dc317088601f42ae8911208a4d3c34986f30efe21f41cf899f102e2f1c35e8606891b1234520430381660c0c4c9861a891b27a43c989be875f0ebc4dd81f1091a20aa30dc3670166124403f836f0a46013c18183390f0e1b1c3e2861b0016110c7de88bf2456274230dc303001602cc1b38491062e148c1b7804f0672110c03f85931bce4c342eb8fbd13261e1c36387c510e6233440e89fe860702cc181852300e60ecc1b7804f09220f8403f861b26561f64221807d0aba2444822869300261b1c54a81ce8d8f13ac34b918a839f411489181cf0e1e1af43038c92839f073c4e8461b8a4601cc181836f0b26379c08983b38766461c9bd45d984a21b1a00bc0171aa9161e2078c90897f25ac3ec44ad8b06070c3f38585111e4bec6a3443b922e08d611a8cba838f19ec026858115ee071a209c37b1a0a42da106d04514ee160c221807d0aba24448228a770d2617140f1c12102e902de24e878b0f8e298c0bc407f816e0a34144828501660ac415382af00fd07762158d4c830f1a4c3458b1480ff09dc1f084430e52002c49f87750f1a03dc03f8369068a35b41bd800b11121e341f087750886168430d87cb0bae077421d8393009a26ac52181e3095901fe13b84430e52002c1f087750f1a03dc49f8363093a01fc1bd40f793661cd44d3879101ee18dc97d895b0b8228d207bc1c3147901fe08d878d07c2002c3ba84430e9e1bb42b8841301ee029c05e80bf05921a9c03f820d0b66061c026407f823601fa106c95b097e18dc51e40f788b61e3412880f708aa168422d8571029e043408d83e100161dd4221874f062e09443768413095611942ec820d1252239c2eb88030b66161c34e45d98ae21bbc54b879b0b0e17645fc83df1489104e54987c50826281c51e81af142d1ca6128872906d239f41a28d6c8e53094408d8363093a044c2b8823e8d8f1b946938eac8c93328c0ec8c928a8f327c2a3870f0e2a31aa2a3c1d9191d02de059852306de0d9c24886c700e61b6405b854713fa0f84005877518a61d3c0098c1512061a6406f85b30092436c8998649074d151e1b7825112c102de059852306de013c1b386c700e609442b885a10e861f2c2eb854707c21f64822872900260c9c05b488b881e138489848218d1a1a2c687477584a21c3c3308eae8e87379c1b7472980fa24448228a77143622b445988430ed622f49c78cac8d8f01cc02783e10daa1b7c08d82511bce025c30d8113001623148bc81628c3709442b885a10f96175c11f8547801614a64fe843b905627fa1f2c5f9234e032447d423f88860f843ec823b80fa157448890450d2629dc2e28175885607020aec55715b502ce0ae859907b602cc1468289050a0ac42cc827706c608ec57a8707047e044c0ba8557051e))) (q (ReplayFast.packedGroup 6 0xdf49a7846f224613d4244427d88c613242534255802e09f412a89cc84fb030406186a684ab02ec00b869f0c7e282c2d08455253902ee00b8255239e022c4e683f7099e02ec25388a48177005c12a91cf04ee1d8419c90cd011627341fb80610ae209f41fb84cf07c21f1435388651f7a2cac13680bb11ae201467b89ed11160e6205dc31701761cd43e9426d9222411453b826d182a100a13ec59704ab095400b92db0db208f414482e70e9e09f434c869e84fb0c3410480de84ab005c04589cd099e1bb413e83e504aa1c1a1bec37d1945095637684cf002e022c4e6827d07ca0da408d80b107ee018412a896b2556159a12ac6ef0aaa095223fcbbd08fd095626784650d4e02f412a84c089ab213c0ea44c196561f142b8827707c2118423f87a90fb2151a23fc911208a29dc18e8403899a0e621f2c4050e2e11fa13ec0170116273401883e5099e1b5413e89c90806129e43286a68807005c04589cd003e0fdc0308465114a118c1b780790566046c27f43e58ce60b3213ed2ab002e022c4e683f700c209f42d0437d97920f4c611427d8daa005c04589cd080600bc6b6856e84e713ac20a88a480eb01d412581bc83631c3c672416982d21e12059cd5d26323532054c0b3074d025e6a28d5b09c233a203fcc411a7a2aa46a68d3301e22fba03ec6e51db603ec6a78f471aad005e00b92db0db20a2403f809704fa01f439d85cb11b62c2c03d859f09d61054231843503cd01f600b828905a20f8403f817f069a01ec03e8013208a129a03ec07f04fa01ec00b8289263e0c5c11e811b25b61b7436a86d90dbe0b441f080970dda1a6449d80e7161601f43ea82b501522a54219837d036210241fb82d70cee13547b18ccb198a3ef41df8e9b04e621fc8488f488363167c0bf8463080e18541739151036244da1bec4331f7a167c18b83e102fe144420483f705ae114433b84d51ec6148c260837d0e6a1ed41f2880d10f63a6a291cfdf2292450c47e8f7488670ff421945118b3e0f840bf8463080e18541739151226e0f840d8c1b122a50df6087837d0d1a2ad2260cedb0aea2ada0d8cf79227e14fc26081b087cb326c2ba8c8a84e73b6c13943bf8d161a4468f407d9f7a0c5c19c807d122241143b48a9514ee4d3c60a826d0c6e30141df840f184a13dc39c40e781ce0c1a13ec07f012e005c1f2869b12762c2c96d828905a20f840bf834d00f6105428880130d3e411486e91371ef2011c13e4511882a1b7436f8667080e10ce21984dc87cb01fc00b828905a20f840bf834d07ca004c822807b094f1a7c86e8f79092300ec13ec06d0ee61f0c13e892104b643cc3ea910a87cb01fc00b869905124c7c96d86d90e9e175406f42738e6a357a087c68b0d2231f205bc013208a036200bc07f002e09cc03480b7021d0f6e03e85c514ed06ce31b8d4e821f2d4488a801308860c5c82282ad10e6233408788c719b101a604b86671c4a01a458582850c7e06ca156c4a71a7216ec5584115822a0ab2139c3e100fe025c05782731222079400b80b70fbe1f142218317113e458c1daccc7118e32fa139c07f002e02dc54a82728713445400986e5208a1ed444f887b22c6043c4638de31abe4e4469142738f8a01fc04b80af002e02dc22183e104e609dc18e81e5067f1b943da887b2336256c3bf86b50d86345c1d3833f19150c769a786371f7a256a139c01700fe1b943e280b708860dbc1b3811b06723ef43da889f10f621148b1826d04e60c741f6833f8a22103c19f8e5318f10cfe68c8d170e022f9a18ec4431f7a09b43728bc719261bf46fa427381761fec4638d5f1c1636b2136c6e50f6a21ec822934f14ee305431b82631d3502de2cd814307b5025e14688ca80d31c5c1b78367027e1b7c36a86dd012d005e0348443016e09dc18b80170026445c026904501b22d743da887b1d46183200bc01700fe02dc14682850cce1a5c0d986dd0c7e0da42f2812f03bb02240608894821f004c66540d998b630446e5833f03b9005e05b806904ee005c2219045034a089418b868915261ed443d81d5106646744188d16802f01fc03d80b7051a0a141c4827300d202dc3e283e1205209b40f28443002e4e9c54980ba802f01a405b807f00f61f141c483e1205209b40f28a9304ee110c06c8317113e458c3da887b0efe32d42bf801681b3079418b8a930f8a1ed44578fdf1eea0c7498c8e71108e14e421a80d90ee2043c89d438987c202dc814826d00d201fc22185710b2e0c7689181e515261f141d3426d80d22a4c05b8277088609b2139c5e5132a4ada136cbbd122209b43878715192630f427c8c5684db244418b87b510f61dfc9a741e58e1e1c5471c8a7b187a024458141b38d2e08c418e867683534c649128bf8816f01fc1b78367027e02dc136806908860f840d981a9009a41140f2426d80f6435495c80a7056a06f405e826c83cb089418b90f510e623341b38343059a1a7c86e910b1fc64a0416e88c716ad06a60d9904500d2013403f8317016e0d9c36e86d50db21b7c1b7813f08860f8404b80af0f8a06a42fb82d9229e23047f08b311a46024457141b380d201fc18b80b706ce1b7436a86d90dbe0dbc09f811b0886004c04b8a93015e1f140d981e5020a06a603d836706861b7436a86df06de04fc71983e5161610d40d441e59f7a110c3e287b5108a) (q (ReplayFast.packedGroup 6 0x19dc39986331ada07fc0fc88df127e017c10340038a72173404080ab01be159c46f8237127e4734001805f8726017c4a98823104e46843bd877905d23d52028c5cd0dda014406f85670c3a1a1c30a40dfa53e05941084067a08a29dc005858301bd00ee0028017050e019c00b86dd1c66273400285cd003e09f436e80171c6627340af869908660014117838b06de046c14383e10546118422c82b300764e6c17382c1208a095a160c3e1182a48ac06f915085471b7400b8e33139a057c34c8717000a08bc1c5836f02360d14143817907c20a8c82289fd11be186c3ec42a3a456305450d80df114622b469d8ca31086260c649428981020a2212bd22b22a1057e00b8005050e0e2c36e8e33139a08bc12b82bf002e001436e8e33139a08bc1a28179003e0d0c16082a90faa0a8c05e80ab17ae27f458b815f19410b061f08bd713fa3cd465042bf8f8a48ac7de8c5106cd095e00b80050dba38cc4e6822f07160d141438179003e0d0c1f080810156095c144846108b21134155803b057e0b04915837b1f962bba160c7c5057348ac7de83e106ce0dec4e9428984ae23ec19082b4850f005c36e8e33139a007c00285cd04fa473c00b80050dba38cc4e6801f116909f61b18289068a16c48e68d02845f105434b847909d63b7a0e7c3bd186105a652089e9147229143a889be81bf1c2c14388ac81b31a9406f40678b9a04ec8e7824700cd00960b3816925f608ba002c017000a00944e680890032009c12f82950e7a16cc2e9893b0c56004c06c40df81120f844cc890f127a41143c940d99216006404483e1208a108c4c88317222a44dc8858d172502036c37c840f073237d204bcc6116ae37546ee8db51caa304a030c0fb1ba9011e31b86590e3e1932012c047082a036402380170062001476180970582004c1f0806116a2073c3a787e12716442c47b928101be10d401240dfa3f21d2446688d110f21dac47c86ad04ee0b4c8e789b30b424542012cec3227e0b048859281226e01840e791150a720094186929d01621d841b4928b04ee046c2b884d4804b126424f80150e9a45347f188cd004a0b7c84a40db9ab20ae462140d9800a011c76180132089025e1448be8808f005c02383f500c2100413e800507c210d4224844501b2004c8229137229a454404b851902c604ec80e40d9803e00bc01882c880df0ddc7604047808e005c06f8013000a0f845059045227e451c06c840908b211542288f7922a2453406d81a3012e01bc3b891eb12a615cc29f83b081b3004c8228317224200c41f0830d226e4b6c0588dc5059a1f8406c827722164bec940430d8dbe1422023c3f7002e001406f8013208a018423283e900620f8489f9137061a4b6c14490cd0daa4374023833922a227240b1433988c2116c2d08f79229a14e41c3430d8026411418b91211a3a0f8416687e101b2442c1c4928113da31143d28cae81bf007c0178031000a005c31f80df059319dc33f873d0d320b2405e80ab239a191c956821084db20841df8dce84131f147de836681bf005c1fb80050e9e018423d84650e2e0f841368289047a1a6408d80df04120c3c15989e508c615c4186904510aa216c21384e122990c3650d88ad050e0c3450d88ad108630547058339099a2f3c62586a31b390ce64518cfe861b228c64942879086244453b860b1c1631ca136c01707ee00140308b2b1f7a0f843e2830d050e1d848e78339114a15c42cb826d0bee0d9c16c915286cf305450d83a7115a201467b860b07310a1e00b8005061a0fdc3e2806116563ef400f802b07c20a1c45283670672298c0b1826d22a10c3623d863f005e00c43ac886509e223540798686850f005c14383f700c216842b887c5165611ec232863f0e2e1bb4058836907ca153413b811b0dde11fc3d484c1045a21b2143c01707ee01842d0847b005e35b43c04005802e001413e82870ba60a544e683f504aa1a7a143c017000a134c14389cd01821a9a14ac99722050a1e34f800500623bc4200801f005e0f8400b827d0046134c37680810c42137421a844d0e7a1a6438382b5015606641b1864684fb022c1fe89cc839f316c6e98c1116a6352c0e78db084b7205c2188c0110fa144a12ac6970ba64b2c9088201939a18fc0b0c2c11119001600b80050ba61bb43a788e70d3d02ee26e80c911a9020605e80bf0d4d00ee36f86dd0075001600b800501021d8436f86d5239e0d1409d82b10c324aac2b24081802e00143b086dd0dbe02ec22a869f0077101c71989cc800b001496d86dd0dbe095405d80170076116415984070d3e218c143403b8e9e0db496d86df068a1b549148163047a4cac16883e1004609f4228869f0d32037c10082090226002c29140058176005c34f800500e6116415883670dbe1b741a184071c6610b2002c7c5002e09541b68317017609f420482f50a1e108c1fc83fb08a20fa401d8277054e00140b193a124521bbc02482252242219c43885811bea4bec402400584ee1f141f080812276450c8a48f7521e2001429c817b06f6237c49f400592a60e1c41280050ede25ac1bd829481032444822865322da286a01dc69f002e0db41f080230dda0d9c19c86d5139235b41c681630cda0204186913b20be450c883914921b63dd425e825b00763b8406d83870f7e1dc40b08828861b0c5c488904514ee) (ReplayFast.packedGroup 6 0x18cc08984eb001602b491588c4815f4cac18b811b07c215c422d823b0c5e1f642eb80af009e067c3e280de815f175c057819f23e6029a057c3170f8a02bc06fc1e5075e274434e40ab80060d8400883c707921d0439f8599029604dc3af82410db6140c02f84dd031a037c23e409780060d8400883c707921d0439b873f0eba164c04b812f027e084c12080310c82017c18140978b260f541d981a10c661b6c36884450995014680c8185122e417c94f8bc0807709dc1f080510b49004600183e1078e0f243a083b90022004c34f8b5101b2411478d8017221a057c009904507c20f1c1e48137028605e41289063217619840c491f902d1005e0099045222a013400b8873012e23344638208804b44340a1803b147a291437c81688023000c1f083c707921d04008801d004a03dc03d8251041a0ac41b5811d068a0aac0b181790155047603d836b0daa11344e440f7804a000c3a08011003a0f841e383c90e5e0ee4376813b04ee0d7c0ea80f70e0e047426f81bb132a20ec331832f232603cc452411d84a2058c0d440f7802204ec1468285004a000c1e383c90e7e03dc26f81bb132a198c0b7822b11a903de00183b907920f1c3a08011003a04ec13b81d5004a0f8412887750352047408980f70f19047600183c70e82004400e813b04ee0ee41e481d5032618d408e83e10eea0c5c54b895b07c21dd448186888353067425f4193a53e000c1e483b9078e1cfc3a08011003a04ec13b81d507c21dd4128828d050a0c5c46a80bd014e25b454b811d10e623346cb411d8f060474425402580061cfc3a08011003a0f841e383c9077215c40d485a100f604ec13b828503aa00940da86631c0e235431a845b09661f1454981e50472256c66240258b4215c41a681fd035a3ef454b85f703260b6401289d08327406c85c908d03263dda0eac911177a0f6c18e41a980061d04008801d08c2059600183c9078e165c1068571077204ec13b84bf02ca1c0c24181d5023a0f7a0b2ca97120606a498c8783109504ee00183c70e7e077200ec1650a6a0a14146828e8023000c1f083c707920ee408d823d0022035c00e813b1ca201cc03d878f04a2058c4628d41122d04ee00e8707002208f4001836506c20f1c1e4872f0e7e1bb412782512656058c089813a803b000c1e48011047a007476781f9089a3a820fcc00307920074039801100f61e3c767807907720f1c39f811b01ae08f41b283e10e821cbc37688b7040e1bbc03d82511ca20c5c22f844d0966159c14c87c51526175c3a58b4e803b000c1e3873f047a0d940fc801d027e068436d86d11bce45e20fcc011047a000c1b283610e7e0f1c1e487410e5e1bb40fc812f0482190402f84dd031a18ac06f87d7058e4a6415a91870dc227940de856308c507e61ea814f0342041c08680ff8da245e206bca77208a08ec2bf8faf1979004611e800306ca1cfc1f083c707921d041dc910d0296050c297825126561b6c281828f02ae035c03c8207002239442fb825108be42d414c89f30d5e12c2008ce51002207e206bc3e1042e17dc089805f001604ec5158439217241848468f7701ae0c0407f423d80060d941b0873f078e0f2439786ed047a08fc2d0870700f6093e097813f048200c4320850a8483019c0d0423f8236165c1ea8241029e01cc0d086db1bce08fa120c59707aa046c083810d08c208fa106c20d001508fe2cb82510ae2068422486d1047e15bc00585d70a5108f61b0872f0e7e1bb42c7814b026e149438386e1045f1904033420980263362103d2a9066d07fe0a588b083f31f142fd403b9ef200ec0cb932b203907761b586dd0686068646a92a90512096415a40df8cf21f5c06f82b4831b19bc144800985ce002414e827482cf017c16b40d98026030406180d882cb0f641b5415f978614d2012c167004a1a3c59e4149851e14d209dc3e11261037e95480868157104c4994087a1aa0cdc07a84b280cf0774115405f819202fc31d833704d60ad2017c199233e464a00bcd5919ee357c6a98afd165d001621a859304e5000e00b8003002600144b489cc800b001400b8b270062000c033823d059a004c82283e10d3e4074017805f091a05e40c2906280cf005c0018013208a0f8409d805f265627f434f819108c200ea02fc0030026001482283e10d3e007c0158031116a164c96d9151059a12340c881a102ca42ea028c24f048100ee831818d1ef1000e00b803b06d2052409980b1051a1d8496d8005000605e402889cd01163894211805e80a31d84383814901620c5c08d827725b61c5c376872b080a09547de87c500a20afc8f781d5039e229c40b884910fa3314033877f1035019e66a88310ff5017e08d80510f8a09dc1f082b1054e017c46f82b90a8d017e08d805107c215c422d80670fb207fc02f406780a2151c49f820908ba0fca02fc7c51f7a121c1cc805f23de33c42148ce880bf27541044003802e00ec1b48149023602c413b876107c200142e68003139a021c042878b1c4a38cc10886db0da210f42c9805100be113446f405f91e223d447692fb11d501468228c1500cd000e00b803b06d20524099811b01621d8496d8717000a1bb4283863f0dc21bbc2c98435045e019c02888a507ee005c002871700764b6c058876106d204cc0288539051a09dc32e83e10b9a0abc15882a70006))))) (q (q (q (ReplayFast.packedGroup 6 0x41c40280a8823b083c08e86f3043a16dc645411d8e16474c45688790efe367c2db8d4e821b044c086926b1495044e0838805078a0e9c3798cbe820f041c35a86b30de620044ad41078e162fe44568879020d043684d85b70b8633e2083c8d7100a20c440040b7810202da054c7e3015102ee3f186f3199902de08380030886045437180bb115a39c438586b30f6a211405b40b38c6e196a054c0a901661acc35b8656820f020408a8fbd0886000c37187270fc60e9c40386b90f761bcc10e85a718c62b641e78e2c817721e442188730d761c541e2864d098a02ea07fc71704ba0d043768227243e0a7c44c80670db604bc0ed40f7881617142db8abe81db26c425440df891622b206dc3c90ba60a5410040d98a1a31ba06bc7e9196902ee38986bd0a3a30fa05bcca9191627dc45e8a88815f32242c189f4812f1a5c20c408181021a3c3498cc281032c543458b0e80ff1b946fc407993fa08d4547406d99a21f6c58b405f86f210244304051881e3dac809403d999631fc2078f468077015c02786c68073029420a8082802f105c3dc40118cf62d7c3458b528017073c58b4009a596057a001c00307c20f1c1e4834d0022002c0bf807b002e167c00481bf037607f401d80130d3e41147bc901d211e00e407e806d0ee6482c09381e909763f8a01dc0030016005c2cf807b001206ec0df8741007600441e387370e7e025c142828d1c0e02dc17a816f09d6464431484770bf90026001800b002e00943a0807b007605fc00883e1078e0f2439f834d06c20d9402b812f014e0024009869f208a3de486e8fe309220b74172910b0596447a004c241045e00c402f84dd040e108c00482b50faa1f2200bc0030e82002c03d803b002210241f083c707921cfc1dc8317002e00f413b8365050a0a340ea80b700a206fc0dd883b0cc605bc3538fbd152e454411082fb233a0b641f8807e80a31154008403d80060ee41e483c70e82002c03d803b062e005c008873f012e046c1b08057025e035c01e4017802643d400b403d862e10241f08241045e00c402f84dd0846114422a80090f923ef454b87d7058e0ad48c385f9216a32cc01e87b510f63a6c65a403d8d261a2c5a5403b828603b42ce8309037500962cf87410e6e4dba005c01100060f841e383c90e821cdc0058025007a00ec009869f208a3de4028836513fa065c80e405180a20d0c1ea836a80a3009422a83b308a218ca01dc03d00061cdc3a083c90022002c01283c70e7e0ee403c827706ca0a1414681d5015e02dc17a803b0e6e1d0427580ab01020ee413b81d507c21edc703901d097e066c02840b78be208bc05d4079807a000c39b8741079200440058025078e025c02b854307aa108c22a83b31c8900f600187370e820f24008800b004a0f841e3859908361f1401e80130d3e411478d91511ef2068c90d84d0807b004420f800b000600f41b28285051e4cca01ec011083e106c00187370e820f240058025078e1cfc04b8137045e059c120402580f2115c22980aa8017000c1f083c707920ee4005802500261a7c87a90451e36005a012c00b00060f841e383c907720834012803d012e09dc25f877504a202dc0288e51033902de18b89b3095a071a04bc01108b204ea01ec0250016004422b81650b41009600183c9078e002c106801107c2009422a803d02c6241201ec01100060d9400583c907aa115402b814f021a041c1e3873f08b203fc0d0402580060f24005801100ae053c08383c7041a0944012400b80060f24128801108120f841e383b908361f14005803d00261a7c3ca843b217500f600183c9002209441f08741007a116422a87a3178614c201ec00307720f241e380110812106c3e2800b083e0944397873f0dda0d8409b852b0a4e379c01e822f0dc21c1c85383e10812106c3e2800b0eea17643da887b0f1a102421f8e9b0ace28f471a8a3e807b0044012c3e108b21f62005d0450016429c4888319073e286c2c28bcc8023000c39f83e1078e0f243a083b90022025c009869f16a2411478d80251ca201ec0cf803d03e20e2405b403d802641141f08599221a2bd40c88730804b025c34f800307c2004c8229137078e036400887411ef200941b292a502be4074885819701b6123428c859f22a1009604b869f00060f840099045226e3de401e8f1b078e2d4488a80110bfe0ee4012817f0b3e01b48a8877710a616242c585390a2a1cd41044025812e004c001904507c21a7c7bc83c70e5e1bb4012836b203a1b7c36a819704e21232012c003012e004c822869f07c20f1c1e48741004a0f5416683b3091a379c3ec40978022000c39f83e1078e0f243a083b9012e09dc1b2801d03aa03dc72880de81ef000c04b874106ca007400880f707920f841e383650b3e137c70383b90e7e09dc0ea80df833e037a07bc00307720f241e3809704ee1d041b2801d03aa00ec001874107920f1c008809706ca00741dc80f70e6e1cfc0cf8e070f6d03de13b81d507c240a406fc7c503ca0c5c40a8873119a0cfc1da40af8b2600ee0bd803a812f004400183c90e821cdc04b80af0275025e008800307921d0439b8097015f01ec03c846108be02ae1268632812f000c1b080110e7e0f1c1e487410e6e0ee404b80ab015e04bc09f8213048200c4320805f08fa1372057c3e126560f541d98157015e) (q (ReplayFast.packedGroup 6 0x25e28080a9026e052c1a081290e7e1cbc3a08e6f0a5e08bc1fd8643053e025c250407d80d2000c1a0807d0192009c56782a70f3903260648b5100fa0a341428277004201a40018005262233cc2b8855701521ee4223911501ad032603e828d050a00840348003000a15c414780a9026e03dc00b800500fa0a34142828f004215c400180a900d204dc07b87b9088e1f1413b931119e61d7c5cd8b350f821c3c06440f7959e38cc0bb92b281af005c2b8875f17362cd4064c95b0c6e035a054d303237501f60108069000600149888cf30ae20d0426d8129026e1cdc3a080c9222a03dc05480c300fa2b3c0bb85fd02b629bc29791c7166a25dc2048971074903de14f809725260ad43698e4c8153000c0108571000a136c09487410151032600181290e821cfc00284db026e052c03480210ae20d0411780bb053e09d4919879c8177052c09b822f1c6602a600b81fe811f1c9c3d98c29039607d2040c6e3126e08143e289710f6a21ec32588eb0b0a262203ec9810afa23c2034c003000a4c440108571068209740a191bb06d61cfc3a08277050a14dc29885051786177c4ac85710a621b6c044867d16a224dc29b84090886466c07c835a80770d041c884db245a0202002c003004201a4920803b068201f43d380b1028a09dc142808f01521f9c4b980048153000c1a08021007601a4920807d0f4e02c4142814504ee023c054888f12c60012054c003004200ec034834100fa02c413b80a924821e9c1428145011e1c14057897d0386001600289cc815f4bec9808ec0811f023c39288d7100a31141cc832b0fb629b2047c571222a2d44047897314960c9405d85d7089d023e628808e80fb00ec010806916a201f413b80af0886445408a808f92b618dc511407d8006008403492410e0a00ec2b883410dda136c09483d50a861cdc39787410c861b840248a6f0ab23b4c02183e30b4501a6001825d00761a7c010857106821bb403e87050b4e089c0b88069159e0a7c18f803303ae066203ec0c9018617f405c808b0042000c8de81050ae201ec03e85cb09d606ac399862880fb000c010803b06ea04142218b51011e09dc26d8129023601f2064c003004200ec8de8375020a110c5a88571019209dc047825d237a080c07b80a701fd023e88a8115011e460c4ad919b0a3206ca07fc4eb082a20f4452408fa22a1b8c047811523320d2a07bc28504ba2c2c019836501fd03260018021007646f41ba810504ba2d441a084db0252032408d812f00661cfc03d820300fa029c5fa407d888644542b8808f020e136407b8409022a1b8c03e80fb1e8e2a8207bc7410e6e18a48e58462811f1eec88a86e301ee21cc3da889f110a2334422884d011e049c09983d1193d04ce37180f70f6a21146d28aad1b0a185c63241279bc236ac6ae855319be3482083c443222a1b8c08a8dfe81ff05b472040c9853e041c04bc2cb245a003413a408f9a2a35fc0478d5080d30d04097809706d500ee38b802100060d04376806924821c1401d8277050a0a3444c86350c7e3ef406480db139a1f14567897d12e625bc1c8895b0526235c7608b1881931bb4001802100d249041a0871700760a1414688990c7e18d436d80c90d2e006c11740c988863ef413b80030042490438285710f8a045405d895b0bae25cc3cc85688077000c0108069248215c41a084db025202c41dc87370e82150c7de80490036053c53785d70076045405dc7c50dc621cc51188cd1e7602a64ff85831925006e00d81730b4602641f140698e2e000c1a086ed04ba02a414280bb025e01a42d38899159e08aa034c0bb01520d9413b8003237a00840828069022a1f147de84430dc61ed443d837523361dfc5188c78817702a41428277000609748de80210ae246ec39f80ff017608bc71988d50b5a03240b084dd08ca04543e28fbd08861b8c3da889f10f621341ba838105fa1dfc2d58ccd0bce326a054c00304ba46f401084db025204bc39f80ff045e044c46a829f0151044e15092a9020f01ec15a40bb82da025c0dd86d1054a23541c78323063619e2054c105004b01ec01283370569025e0b687af054a06ea040c3951d9e0ad2010c00301524c4405d8277050a0a340108b5102260eb45d486f1020d008613b931106821c5c0108365026e020404b8e6f045e1a5c1ad40978b661c8409b87bb0e1622b443c8ba906b61a5c04b81330065008613b931123761d040a4840900421eec38588ad10f2020439086531751020604081128177000c05493110886055c88a8b51024e02ec6c881f3025104ce09992cb02cf102474d40bb81760e9a093c44306b62d4488a86e3074e227c3f186f31a3221ac0938dd718c6368c7018b5882cb16641eb91f30155055e00181290e5e1cfc05484db026e052c9888341045e39bc71981630f8a055a0b1c1290e821cbc39f84db02864c441a081610f720a7c94182750da60b1c20d91c7010e057e23082b482af1eec1ad870b115a110c37188730fc630da09dc637021904ce47f85bb13090436086864c823b1bd43798d74821b21f44599226816f4a0c14f8556815302dc00180a916a2036c3e240a980060d0405b80b104ee1e9c08d80a9021a047406dc34101620a143d381450266036c34b8e2500ce05843e741279b8e374462e8b55070a3732083c70b23a622b443c83728153) (ReplayFast.packedGroup 6 0x1b7c9bc9282830302b403b8a9502f21a6434887e30ae205ec0b8817700ea1b7c36e86651c66015a0bdc2d10e1e1b8c3488873119a225c0bd8161928e322c0b08c8e82f71c3c34886e30f6a211400d8a2c82f31c3c371885f003620b20bbcf8324421292056ca95015a1c3c3718163160e006c58841638e1e1a4437187b50fda05a413d816321c2256a0b4cb6f00362de20b1c70f024a1ac464540ad8e1e1a4437187b510f629fc5288a47081e3a4a03bc0031dfa000c49a869100ee4ad4853839b00261b8c0bb839d00f6154427080ad0d3205e45dd40ad800624d41ce855109c2297c49384f91f121a44573827b02d23b2c056816282ef000c03b92b5126a429c348839b00261b8c03d855109c205dc572869916ce05e638a80930d9e05cc193800111b905de00192b50aa2294448a84f91f121a4408c816989c2000c1cd859d00f6004c37188a701261b3c24b883702e60c9c204880b09fa0ad4886846504461f540e94077800605a40bc839d00ee153c0018177073505e6001893512ae000c2a78003073605a40bbc59b0aa2284c34586e30e1e21cc44b88850c6e37e43558e1708121364212815082d3000c49a8f89152a05a20b9d1fd16e105a600181690e260b6a0b4c0030dc6006c5094165919a225c23986aa82c709ec71741618e1e1aac4638f3b260e226a0a4c07b00060ad40a48b8a82bf09ec98a415d8dc61c7430986b310dd04de31b801b024a04da0abc57f081e404c54286c11c95053e20780668297000c03d86f1056a28440a4c2930165051679d853f1c2d04fe13d8e9312b610243619081060904de35e805082671c6c215412f8a06111a095c7111025049e346930a8227166c17941038dca1ce207bc6fb0d41037e2bb81d881b7171430340c9800611aa063c5c30d2221e42078328817747cc76a40a99efe2dea04bc0df0e15021e0ac804e810314042c882fe80fb0a7c0c040678dc6019c456870b0d662d22033c84300cd01e628085910e0a05c48bc406d8b7e1b3a033c8d310e5015e2b6862c809f1bd42a4403b9a1e366c2338dca805730bc61588611851009668a86911b85008660f8c21184e031c614401d803a2b042dc8a9e803b171c2dd8cfc8037103c8054017803e040a005cabb05dd00262e981a6800b3be43428f128007001400b80090006077c00d40098012000c0ef80db0015006e6488caf0b6e01b200bc00b1756002600181df000a006c00e803b0012000c002801b03be0072004c00900420d94142800b0296050c2e7800500361a7c00181df004a1ccc00b84eb02c9009620d85cf000a4b2c0ae874f0bee0b6479f81fa8043000c09480090286001400d869f03be43d4221800b03e6094485785f705b23cf486584b7243206c200ec2ad00d9006e001834100161a5c010807d004a00ac00e828d00350076001800b0d2e0084012870500fa00ac00e82a1068204a43a0801b0032015c027804b89ca12ca00dc5430036053a015c717068239bc09b814b045d0096001800b0d2e1c5c1a086ed09b60a14146889900ce487c025402180161a5c00181df088600141128009023600840088317005604bc09f822f1c6604ac0b08b0b0b5a1d04089802500f60ad40438409009a1ed444f8845109a02040548079012d00ae18b80110236110c11282ad0f6a227c66c884522c6233c79d80c90d05008600586970006077c0a18137029603dc1178021050a058a004c009000a000c0ef84db002209dc221802a8013000c005841b001102c63458cd481532ac455c877d1599025e6968d3925ea3512040cc43188e1df462a4079a1221482004c5cf23761cfc004403d9e2a1ed201dc205001500ae18b8225198a0ab466a919923d9005e857806c801700ac00b83c9000a000c0ef87a702521f1408d827700163ef48f7803c8057282c00bc00303be005c002802a803b000c1a0803b072a0d9424e4017800600741a080050a02163c0548137029625a400b910d0eba1d040948469050a10d4040844e802f163c00185010152077c00b8285012d0076002800303be0074058403d862e205c43e8cc5020e37144188126803b000c00281df003a00ae2218fbd03e200f200ec0050006077c00e8143029604dc07b822b034a4d8408d802b050a057403c402b828604dc00181df068204a439f8741025600ac46a80bb2552057a015c275058e00aa00ec0032376136c3a08285051a00741478455015104ae14f82a111a9049e41a8d1e820f229c40b884910fa194436086370a42354a07fc58718fd035e6c08d530ae636d201ec317007a3352064cca11c12324205cc651102218dc6ea407984a242ac1cb807881630d6c036ccd500da331203cc079162d00f6662803d192101e65478c7f00f204aa002c00503be000a055c0bf11c5008607b802080fb169c11382a107c501a6619860b181d00ee1a080b1007500ae1f1879c804308ac0b08032800b000c1a0800500fa00842b88097050a01a4055802b0116190c4618e6e815715c428080a906ca0a1409b870506821bb43dc80ab0cd6230c30140ab8a021c142b883410dda1d74297872d1cde06647ae8081a2f62292034c003004215c4002806900fa025c13b8501015204dc0a5931106821b8c38b8e6f0c6a08bc11586810e661cf434b80b9126e14bc22184090102224453780ab0bae13644808e1b1bfd))) (q (ReplayFast.packedGroup 6 0x32742bc8cb682af1b947de895b0f6a1b0c3f6835d02ad010636986df0a0a140c0cc402f8b32000c01780b70f7a09bc41681230812116420f84170bb60a7c14182b5064e1a2c0208e9a824702dc26b83050da61b5c36d86df0a0a140c0a3820b250502de03d863c805f00bc057c5990b92000c102841b238e02d404181e7024500be05b85c90006006c1ad827705060a2c057802f1e6e0edc5598dc902c502be13b870523862ce43fa826f105a02bc92c402f84ee000c0b48691005e066e2048fbd233500be2cc86eb09ae229436986d70dbe141401740b78006114427584d7060a1b4c36b86db0dbe141428181992202051c3de80b68333006c08582a701820f8c1c841098b3a04f4249400f9c4a000c74a800f08ee066405283cb0ba61e2408482108143174c0508f0083330f9c36282c31cc1026e34b91910cee08c404d8236832f04bc2e9841b238e02d40cb8147095e0b142ab419785060a2c3d6810a832732142da8c8682a739ac459876b110622b443c86f10c6e1dfc74d86ab1146196c32c92e124c2221a084c10902a5062622a8fc882ef392470a412982723aea088c4091dd103c638a83bb10e5015e02b80778006153a02bc00300ee015c1ce80f114a1015e03b92b500ae044416d85dd1d9215e4102817280ef0b6c38786e500ee0e7452885510d162b2c5b3407780ee15c402b85cb2166004c34b81110252106c0f3820301f243bc0cf4129822215440dc870f0eba10245b28a5f07860e946884111822206e416d86f10e1e3e2427b8d110c6e2d9452f83c301a7034c72940779cd622b43ff8129073a01da094c11103720cb43f141118d161542078cb8116ce2dd40788b7280ef3bf40888b8080df13ac2e5841b07ae166426b83050c664d9495c84aa80af000c994854f1e4e171c348801b04ee1c3c02b83c300dd015e00d82770e1e171c3488b6500de284c3bf887722c6015c1db406f92b618dc509405780de231a00dc01b18ee000c0948057003601dc6808a87193232cc3d083c5012501de0948057003625445438c990f4201dc8f481771982331c5bb86f50f421f8c4548885119a0f4465f417780ae006c4a88129198e256438787e30ae20dd40c4807b083e105c661887511360a7c97741298d1a006c661407780363c1202bc00300ae140400d895900ee004c8f4883f1fe613bc21a81310b5e00cc047c29f1f0501de00d805712b201dc782883f0a023fcc2778435026203a203bc01b23d1015e001801b12a22a1c3d0805719821b8c65f812b194d015e00d8b77150e1e844a88c89074227d4092895918521c5478280770d32015c9d381c10d1a330a02bc1710b2a01d40bb85950dbe1b7402b866480ef006c6148715150e32245bb81250f4225443718b0f0d2a023a00dc01b077201dc0948efd0035060637a81ee82c72dc41e18a808037000c00d40d598e232047968c6e80370d6c00d404190f2225c9c7401b81aa006c3dd804118ea31c42bc8c7d0d160e9c3898c7281ab010400d8943274a01dc03d80cd1fe6198c41d8163023631bc63a8c7918e615fc37980d48083006c02081698f76053e371894116da31c46408c7918fa1c3c3458dc9036237fc44d827b0bda17bc407412794fa31bc5b68c7105fa0494242404180364e9403b80cf003601043848c6f16da32046398c7918fa1c3c27b86370d160602069c35112b5010600d8a7d18de2db46408c73024a0104735401b8036429c001801b01a6049c348814f0e1205a42bc8ca282d32dd464b8cb502d21c4c65241698c6e256c1a88e5309f632920a7c0d3024e1a4461b87bb074d049e03b801b024e033403d8ff30cc620ec4ca814f02c720fc8638141086a16a40b0c2190065053e00d80d3169e01dc093801b019a08b4348814f190e057464740d381a61a44371870f10e61f8c0b080931936059464f416180361a44371870f150a325c61386091949055e5ba809316e1034e03b8127003601e400d86910fc6034c371870f0f6a211443d8873119a225c0b4816302ae0582093c003024e49620c6c18d074d06467e38b74824f006c34887e3006a0e844f986e30e1e21cc416816504dd00d64e2858516e9006e1ad8077006a006c0c880cf0dc62a443868b810d22333466b819319a61c4445480fb113e225c4358126832733342cd8189081230dc6fc4191806a000c92c418d8e26034200dc0350dc6006a09bc0030d221eec09b8b6f191618dc64782fd190a1c4c0c0c95b06a2047a09bc6910dc6053c2ba8b71150204dc64d401b986e324c00d8ccc806b000c01a40ad929e15d44a44065881e148201ac35b0069018e07d8df9199100d603b8181006a1a440c6870f0d221b8c44f886b10e6225c054863901f6086c137403580ee060438786910dc62a543da887b032200d40bd80ac806b2a5403d817f0fc615c41b8853902e205dc0668ff306924c340e8806317c63a040aa85d71dd60fbc17b803511720194770419190be4e44054418980f61724297830504061b4c36d86df0a0638cc318829f00fa0ad404a839083030d6c0c081890d2201dc0c6c7e30ae21bc438786e3019e063464d8c2b15121824654418d8e1e1ed443d889f0b9218dc6fc877f081214bc279876506a229445b38b730c122dc20c4c0770e2e1c3c371869110e622143f185710b921bc441686371bf2102429786d30db6) (q (ReplayFast.packedGroup 6 0x170c64340218e1e1b9402f857f01ba37e41dd802080bf1b94643816501e2008202dc02b0012000c02d87bb10be09bc4169241099a1a2c3858637021a4e9445688b304ee21e43b5805e80b701ec01583cb00121eec02d86810d16043c44985d3014a062438580db1972323c0e48c9e80b701ec01583cb0012000c02d85b3028a1a6c0528189028e036e6f4824709d600e40f39191154e04a406d41478f76041438588ad116621e43b58147163a053c3bf8e9b0b7a09dc20483791759051e456887911561c6c37281470b7a32d464b86370efe13d41a88764828f22cc3b588ad10f2322c0a38c8e828b016c38d872500061eec03d802b0012038c2cf8247037a06fc0ac811b028a2c6c0a9870b115a22cc43c88830ed61dfc74d827702c6170c5c685410291058e5c18b95091e1fe20a9c59f00f6000c44981ed02a6136492b85d71e76138c466842510f2059c2314153879637a403d847121fe0ccc2eb84e924ad05163dd81450e1622b445588791086259440c81530b8613d42a58c7918fa147c21292ed0ff1054e6458c8f18de1fe42478e9a828b1c6c3dd889314e2028c2e1857518e1028e3728c8b0146320c31b83510222228429d853d09c5044644288cd0289038e082809680b701ec01583cb0222167c2e68de9048e2a9c0df813901c604442cf807b0056091c0df811b0006016c3dd800915da1c2c456884316de13344c18b848223000c02d87bb00560f2c00481050e1622b445988790ed6044434d80a5029e189c2048153193e07245d6415386f209dc3bf8b78829f2e545c981478efe040474d41118f7604145b780eb899a2db2063c713170d016e03d802b0796016c2cf85cd1bd2091c55381bf0272031c071c69b014a13ac01c81e72322036e3229257023216bc0c19196818f167c03d802b048e06fc08d87bb0012035406d80c70999036e6498c8f01460d540bd40c785a2224c538870f02f60d540518181081e031c4a68c9b022e233497d8d0b260e3cea051cc8b1b92320a02dc07b02fe00ac1e581e100120b44082805b0ba61a6c052818902ee1f34676409d874e4c541ac813280b7000c3dd81050e1622ac8b188ad1086259402d818113060d5c0a7405b9916324c6478111190d00ae02d8009000600ac051868b04de01ce039809c814700ac29c805b0012000c06d807310be2824137882d24b21c3c0a98583138a1bcc31b85c507860e944ad835104c501ce000869b019a092c01782a9054e0a8414f830f060e021405192f900e500be03d802f24da48b415a40db805614e402d80090006027442f826f105a06442bf815324b1027e23683c302e90276000869b000603347f989951076018c15482a7061e0c1c04e8e810af60dfa031c0cd00f600bc9368561056900ae02d800900061eec04f85cb00561c84345826f0b3e079c20488930e1622b442180e3174229640628b948057000c004802b10be282492092590b8a3bf43f1402b8006002402d809f00c60a4c2e587bb0b3e079c204802b022a1eec06d8af10c6e1d9c74d40db8f7629c438782fd015a2acc1aa82e2815b1b943da8df9108a326c5448aeb1915018e00187bb0012018c42f8a0904de20b4920925902a61c3c27a87eb01b62712031c00900b6027c27585cb00061eec2cf807b03ce102420e8415028e0ad4031802b8e1622b443c8e9b0c96194c55986c10cea0be41ac802b15121254645406380063bf4916838f02da04543728a71015a1c3c2d7803301d6018a0a3c40900061eec34d82770232194c3d7816d110221f443d86d1071e06ec3f988b302361c2c1e786e51dfa48cc8e48679222a1ed40a382d526d62dea0a3c4c7049215d461041198d360a0c2f8810b010a4642088d15902a5027e0018009020a1eec38588ad10f2210c08c809f0006041438588ad1086044408cca970d16038c5be4111952e3bf4082870b115a210c1d3871502320d646118c270efa3082071ca8d193e2bac647409f8efe2acc50f931480b7002400d82a700b501ce2c980cb0bd217cc21b844f1eba1b7c0c5405b803609dc001810f152a016c017882d0c6e49643878efd12b5016e0018a9500b604dc0b4405b85023c240c081628083217c9d284f9032100be38280031fe61ebc76e400980821744017869b0312106c09792cb032e0022017c041005e016a038c08900e1016e08483cb0006097c137882d274a1bcc0c884e100b615c438588b30ed60a6a02dc05b0ba2000c0718347053e0a0c07580a900e6045c088819c80e71b4c368852f04ea102415b87aa80b7027c1458073083e051c02d419d805a0d1c14f929281c71f9407141098ba20f2c03d91010b3a38c409e841f082e1b6c36f8505224a176c085829f04ea0ad44648108804b193c32986370d16009209dc5570ca901060018041040a1eec01786e51dfa01f4137925904661a2c6c881b080fb1a6c2e7841b259601ec2ce80f90a5e04bc09886db0dbe1084085829f00fa0ad41788fc08083000c087801b054e0a2c1418277005e01042c7850102761ef4416844f0efe175c43b91631e76496209dc83f019a3e0c21a89950b5d0106001810f003609dc020819d0ae204ec416419d8b3a00bc03c804180360ac41578277005e000c020819d1e6e0a041db8ab308e237242708c96833b3ef400d8277214e05a4348919b081214cc08d81568333) (ReplayFast.packedGroup 6 0x1194046844b075207da03ac69310be2824807801b274a09dc0f590290122103c71e919a805b20e470c814d005a0a4406c40639412171c2e293a5040a217a027c00f00962824004900f006a34bc349804f00c6217c915809f138a2dc4090813301bd018e0048d2f0d26403c372806301a21c4c3da87ed10f604fc03a4063801234bc349900f00c5013e007804b141216ec068404b801e00243728d2f0d26013c42f804b00f2160c4e29259078209ec38787b512b6466c3f686c30a320d7203cc04b001e002469786931e520122027c04f001e00d441c8e190eba04d420480d1040a4e9420b80e9066202a202ac6932111013e004800f1a5e012c02a885f2456023c4e28b7125ba13d445688431c120614027924724b101560258009001e34bc34980350dca0154091840924b220b43878df9078201d64e2857d16e101560048d2f011e27145b892dd115a1d4c5b3404b801e012c42f85b701a1012e00780350246106c9d285b901a101263f19258806b003c0048191009601d48078a090b8234bc349803510be012404f81e3138900d60048d2f032228242e087050dd6140403c8571006a405c05482050e2e006c064841f00aa13f203cc0091a5e1a4c50485c1201e4c5413b80d880eb003c03a8049010501d6004800f1a5e012c03c8097006a0f0403a4097801e020e068819101064962047c6930782057a041c5dd1d9101e6025800f032216fc10293a480eb17440078ee92386102420b841f026a03ec07480a880c74c5413d8b710dea0632025c009001e49640419227115a34bc387804b1e524252025c00f032216d4068400f8006003c00f8079009600be0b8859500ea00bc15080cb0be610dc2fa404b801201e4007801f152e03347f9883b0236018c1898187201e012c1a78b4f25d618dc387909512b6221413b827b0295012e807804b0fc604cc0e08a9080f3003c02dc0210049012e5b48b6f02be2c1a022d073032500960b887051fe6165c096813900660c9421a856a80430d1c047401f819e01e2007c003003e003c0bf800906e201ec0108187002e10240128b7916e22dbc5be8b8100d2178c2e28a50804b061c3dd8025112629c4012870f014615d464d8b0900d20f0412480ac804b1c2c45688791086009200bc4eb0b3e172c07684630e66071499683ab0c5212ac00b906680431eec082870b115a21e4421885700422de45ba891316e22b941d18b6f0c6e1df434987f700961934022840d04f21d5407e880916e500863dd81050e1622b442186e500421c643498b07161a2c44584877d0c6e13d41a988a080431c2c456887900421dfc3268b6b191632d435d82bc8043008413d92b0809721e474d8b1d0c4d009632980250c95007e0048187003e403c00785cf0b3a03e420d807b0fa204bc8e38141053e13cc36d925f0f76016c04a80a7056a09dc132804b1f821ccc0898097033218e4751918310ee295c6928a72812f4c548e98abc80971a5c3e483230095016e05f84ed11c5007e8d7800f800600240ca801f001e403c00d8a9504ee4c543848137024d003e00f800f0012025c3dd807b048e167c0df811b032a016c4498aed14e2035438780a30aea103c0348c9a80b71eec0ca9227115a21e402d802116de182c5b64097803e3142034ce9b022e21dc26c91630936495a012c6c104f60d6428f8b06801f002400791bd0f7604140ca801b15261c2c13b931500d222b2007c7bb00120654082800f0e1622b443c805b004200940758b68804b003c0828009032a025c33a8713018e103c5c8402186aa09ec04e8b06803f000c00f8009004a016480781950042046c00d8277201e0654372835b1f7a1ed44ad87ed0d8618dc1ae8b7880b31724123813d117618f2012c01f0012014c1e64021803609dc182835b0335007e001801f0e820024010801b2202107c09d859d00f60a7c02c82b48043167400f87410e7e0ee400487c50dca09dc54c807b0f760a44016829f04d20994010813d220238c40df840909e6497c122802510fa22cc38580dd222a06648cd817d17120cf461a40dd8c5619f426785ea80430024148826504d200c40168277004218ac06dcac90cf9016609e83dd037e0c5492f401f8012016413b801e80b3006c09e85d1220238c48699154803f01ec2ce80090f8a0a9c06d81bf003e4404718840924be00941e788771f7a458c3a691051a12466a00fc0090f8a403c853883b04a603cc06e801f00b210e445240dd852200c421c819b08c5036e00487c5023604f480790a702ad0366102801a81330224042830a8107446c0c84021a14e00848c1819880bf172409d405b8efe31e42668c8a808746bc08440419f7a3644439402b83921c2a010c10f2629003e39287210e36038a004c05b0056002400180210d360294020885f04de20b4021819109d6020c8c8800f081211943ab80a880871a2c2de857f1ce222b445988790c4e1dac080877e80831a6c2e98ff3019a04b409c8245008600a496584510c890086001802108ea217c41693a50b86103c31b92591fd605e42c188508043000c02080031fe6033408d8139048a010c4a1802100be247c0d789188043010c4a18ff3023600844a481af12b9010e2cb817100861c14065885907c6056a02fc91d0afe2462021c099086a010a010c709021e299c1a78b4f0e1e0084392860101b2)))) (q (q (ReplayFast.packedGroup 6 0x16e450493a50836048a007c009001a003c00180151996496437c86e519aa1a2c07781b0801f0024001800d19761b9466a868b001e437c10293a509c2012c92c400f8012000c0068cd50d1632ec37290df24b2328401a8cca801b00340048968801b003c008800300123d5c12380cd0012000c008800f199633547ab85cd001a324486c87230b3e33640348409081e079c63f4011801a003c2cf80030012089400c80111922013401785cb03ce10240588048805f08941df8c7f081e012200cc475005d004603d800319220044112805518fe005c2048ca1003213d476b85c5008200c45dc8bb500d2296a018ced709ea0894018851700b618dc74d810310f20cf40888c6c80b731845ab92170ab63a4a02ac5c3081e0062024c6e51bf201245da404d8b6e32ba020cbb718d201046ec40498dca466c3da835910f621141f64031844a1c840188b571602010631b833d020500c6390822504f63a4c43f88490a3e0d4c0248cca801f000c0048041001e00840128f56801f0024007804119aa1024018800321b23d5c65d8e951996136466c8e850bc23282025c70f1bfd0106018800d001201040108ff3004a046c026805d00220894001804a80830034001800900aa1a2c02d8041175e36d46b884f50dfe0054112804f8c6e034a020c0550012013c112800300122dfc2de868b0dca229c424863712b600241ac804080b71a2c00486e51a8a34b46a980151abe00d637f803480ab002466a4027a4f22182007c00d000600240078f5719aa332c430887f1092016c65d8c910e4a01540138e8b174501561ab80418efa3282007c0091976000c006803100820024648806300aa003c02ec021004a01ca007c68b001201ac06b800f0e1e377202ac003001a002464880630d1601847f9811b00ba01545da405d9fe6046c3f880030dca017c90b805c80c31a2c004806100d721841d2887f0e261af4424851b0ae6359a030c6e5242e035c030406380120052030c25b0d761af47218650808300c40068003001236f46ad85bd1bb20104010802500be01cc008405f9fe6046c02a405da1d6041a02ac6370dca192c6fc887f0d7a3d22020c6370012356c6de85bd176e08846c384f50dfe3a2c4208d2518d100c6006800901fe0024006800300823d5c6658cbb00b600c2020c00d00820024890804f044a0e92027c0091995010600483bf22421b946ec8df90e1e379201ac5e1036100c66508c9100d631fa013cbaf1dea2e5a007c6e5102e1ed443e8845004e21840074027976e3dbc6ad400f9aa63dbc5da400d801a003c8d7807c801f003c00483bf001a000c0218f57005a050402f83470506018c88b8031004e135a018c6e508120074030402d8b36172496885370a0a140c20f810b004e21d2006c00f001a166c3e88021009d0036004800f006a050408d80b700064364008807b00be0a7c006801d044a00b2006c00f001200d40a0805f053e0d1c018813100ba02dc00190d90022166c372801d044a02ec40b8095066e21f492f800d05c20c4426b8275081209dc05c403581f208942cd85c90a6e102405b800321b2004400e8018805b000c03a82b4801f003c020807d001200d40a0813100ba000c7ab802d21560efc3729117113e21348b18cd100aa20ba02ec021107e10d4019405585b2015440f8082805b16741df90ab00f604c40a0811b00061a6411180790062140c20b843300ba118c2038741044a0bb423d802d13ca3eea041c4671b5901e609881410c62042c2d78182806b0104007859d00f606ec0df816d0cc620ec1f5825301e600d420b841f02160582030cdf900c1018e1418182808301040078003201e00242ce807b01f2471c20d82050236050411290af0022018c03ac2770059018e2818557053e0ad492f809501ea02aa02accf11a0e30ec54f92f519f90106004800f0006403c3e290ab0082046c112804b805a012c58b402d8dca205c43e877f005a2ed2025c27b16fd010603d859d0006403c0df81bb044a198c41d832f01e6006420480358a660ffc23140198dca00646fc8b56801f010c00791af0f89003e8d7800e804f0a7c73d923324bd006637280551bf22ed2007c009162e002400190d921c608945bf85d10b3a00d2004c009001e000c3de4009801e002448386930012003c00c802900060a440138041009625240318575129e11d40aa8ff280c7241c00c8029052202140448bdd0b3e3f2a025c04b00360814025801b009f01ec20d80168097014c6f440418006003c4aa8041129215fc00780030082009c00c80090096403c0aa8ff312aa252427c8943011602142de8067081212ac26c894f0dea183c04e891a8097003c00189550082252427c89430b7a012c4a781710e0a030c06083e30bf2056c217404b8ba61bd438588ad1086189c4c184090236262c9654041801e2554004801900520a44025801b008222b40318579009d018e38586f5009f08144a740418012403c3728040809746d409e894f126e012c2b88579070646bc484891d081225c402a404ba36a253c37a825f126e0ee41d391af12e101263728762806b09ec02a91d7005b1b94829400f8006003c00486e5006a012c8078a09009e018c016885f1a5e1a4c03a80490ae2160c4e2925908da405c13d870f0152256c8cd88a701a21b0420487b109d6172c34b84a90d8e) (q (ReplayFast.packedGroup 6 0x30c40088029001603e40a1841b007e005c8578efd0b9e167429784f30e260cf4021811f1995002e01480af0015016600f80448077000c01d4037800600da029c00f004d0046001805280170044005404d80ae01160018016807f007c01b40338422104410a4031a3a200c400189128063259c004839d1249007e0048033000600f4018857f008a0154387801300ae009c03d803f081e016c2e98e6b003e22b401a859700ba18dc021874f00c21b241dc88e6807f000c019803d006215fc02a8e6b115a210c75b80528067002402b8a0b0012015c01391b500aa00c477b80348057000c0214029a35e009a00ec4eb0eb5005e01b8059176500168da80268003009c00b910d0a024c4c746807b006608142c78a9d003a00a439e875d009e46d4004800100263d5c66591171a3a001421a916708c618d4251830f113e09dc435895b0056373a002c01d002e44341028009002634742809313236a3d5c74680010e7a00cc04c8a9d02621d742c7804f09de042c0024033803a005c886873d0a024c4c3ae858f009e13bc8da8205001200047468d0d00260abc7ab8005800a039a014d1610ada054200ec0170eba163c102801d0a024c4c02791b500123bf413b8e8d0052015c01b40299f7a09b4665816b007d007600b910d153a1cf428084ef236a08140048001036e039c11182c3058a020421a91670faa018c03d82b5066a181200bc50109de46d41028009082e005c01485c90a5a0074019804d1e1620ec2fc403382de1e2c019404d8b1e005c34c8417040a463c77380690ada10dc16186a70ced007634c8641003900a68e18131002e105c28084ef040a00a4111804d124500a634c80290112030444a8068809b005c34c8417040a00761628068800b0adc01f82970009005e00b84170a0213bc0268029003a050c13f401da36a005c1028409003901368da8205002e006c20b84090a020134035885c809b46d410280170036105c03386cb1246343488a8efd0099019e00b850109de46d410280010e7a039c39e8ba5059e02f415d40178012005c03684170a0213bc2c786eb00de099c019863102de019c0dd406fa36a01bc0b78131243e44aa037c00900da105c085403f982236c46cd8dd3007e316a036c409040a004c035c9791322261c1988998809b3a34038897913362634193804c802f081400487170e5a4434240801680d3036c33c40678882115c97e406584f60052027c5b30a5e0112024c637009d007688a8d0d1d1a006c665801d1eae012403f889f10d600aa031c07b0b2e118a030c6e51c25017e2e1806480bb0024509405b80124ca202cc0091e0d0156004807680a700243cb4005800a19c2028c7130c11013e2e18050809b1384036403180124ad2008c41b040a13ac2cc8011006243bc95c921c809700245eb40278006009a021c0090aa1010600480031f1100fe37e83d30e8d00f60048f888077002449a403780123c1201ac00902e63282018c73304c100b60048056804f00241cd402580123442011c68b007900860138f3a80331b9c827401787c2008a005c59901690026005800912b1002e0018017003200d400b8009009600840058ff3019a00946618cb3154a31dc016822d191215fc0ae400b802e012c0108035001224ac7f980cd004a002c65f8cb31912046c11686f30afe1db430884f301c900b641f84350c61005e0048017198d00ae6e5803b1de5005e004804b0062005c6448c99198600ac3878cbf006a31dc17585751d921a343d087f90bae1ff4543401780621724004804b002e00ac021802d028204ec141801b198900c60158009198632646598cc518ee329c270860e8057012c00b80090056172c2cf8c9903ce102420d8031198e33145438c89018a15d4795402b802e012c34d8009006e0f2c05291af193232fc65986ff006a04140158c88806f005c0258009001601f464c8cbf0dfe33145438105191213d43b6812516ed007e27a80410bc2021a00bc01f002e00660258021007e006200bc0170f8a005c025807b003e167c01a8009193231dc37a804d016e091c64481bf0aea13d42e18036809b002463b8009006a2a1c2e38b5b0dc6331c387889f22c643f46534017809601ec00f859f006a00242758cc319322c3c5ad868f002e106c0268c89150e15d427a824724ae331c0de85d71219005e03d8016809b102420d8c890aea1714033404b806a00248f4401189d6172c1eb806f002217f2024cdd91b52347c0958dde807f172401f401f803e002465940418de217847968e910c21007e01a800916b6331c661870f0de22c3c34782bd003e331c8f48b5b008201242e085bf12ea2a1c8d78c7680930124347821f21f235da024c70f023a1b8c1d38873012635dc0b28d7480832d5477b8b36803f00248f4801f191100d60048cc480630f2c2e68247014a1e24108812d2399003e8d7800d80a60162004c003001a1ef40048003001e00be61883bb16fd00567fe883080231a5c05f847709ce06aa007c009001e3244006800324b200240018cd50d161c3c66586f9195e13dc2db804f16fd003e00780110eba1024006800324b216340048cd5199618dc37c886110ee458c43488c71e76385c05983cf0bae1aa2008c009001a004400192591942332c37f8caf0bce49643728cd50d1606c2008c00f001a000c0048caf0b76) (ReplayFast.packedGroup 4 0x56019802d009200c41e08009002a0cec01a40238dca008a006c00d004d012e1ad800b02290126018827b0065001e003804a808f001c665402f800e00ba020c007208900e60038c30806f001c65d4035800e2f9a019c007164500c60038b8e805b001c68f4029800e2dfa012c00717ad007e0038b4c803b001c5b1401b800e36f200cc0071bc9004e0038bb8801f2a3c003c0450012009c00f80570b3e12d4004800700ae007c01382470b3e01ec5558aa70c7a04e4020800f0076060400d8034801f13ac01c800f02323a52007c247095e029434d84eb039a00e48c88645232e19cc0c74007805a007c01280210dc60154013870f048e003c02080070076006420785c310fa192c3da86c1108a2b1c02f4007804e0024123859f002617342758697003a38940e680a10e6e01ec01881bd154e157c11584c30066026c0038462804b1a2c015402180063ca200dc009003646d4026401b8012305400d827700b24e4c08d80030a72011402a803b007a010c01280491a164bec27c8691081e045c0708047004212e4014401b80b24e4c08d8003003646d40088037009300ec01e802509ee012202cc009009a091c02c403f8b6e0042018c2470a8900a61148030802f000c01a400b804e03e40a1800b0012081401f8b7f23f6002c07c8143007e))) (q (ReplayFast.packedGroup 3 0x1a4400880450dca00140008017001e01540288038801b014c002400b8ba204f42cd8d1b0485002600580058012007c1a6803d000a007c1a6802f00821ba40128055007e1bf43cf400580561a2c02240018002002c014811b000a1d742048045008e000c7948013004600340254005800600047948045008e00a408d800b0b1e140400280130812013c00d80430f8a011c0228f2900263a3440b876b05360052002c045008e00a408d80010026008c002804a80271c3c35f801d0032019400940298002163c28084fd22d20114204804b00221c4c001900f008e008e1d28042803f000c014401b8036007c5ba827b0045) (q (ReplayFast.packedGroup 1 0x16fc01c80450d221b94001802f000d0036022800900761a4402a80050002005c37280390042003401b85bf000f03dc003400d801a003e02280090076) (ReplayFast.packedGroup 0 0xf000a0034000800b004d00060028001002e015401b80090076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40388 : (runProg 6 (evenMask 217) (s40388,get4 s40388 0) p40388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h3 h23 h28 h32 h55 h64 h79 h84 h93 h96 h100 h109 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40388 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7073,(R u1 Z4 1)⟩,⟨Z691,Z4849,Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5480 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2455,Z5980,Z2455,Z2455⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7337,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z4982 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1922 u109 109),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2772,Z6224,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z404 1),(R Z4112 u120 120),Z7637,(R u1 Z404 1)⟩,⟨Z1119,(R (R Z5233 u93 93) u124 124),Z1119,Z1119⟩,⟨(R u121 Z2112 121),(R Z5732 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6512,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z547,(R Z4612 u120 120),Z547,Z547⟩,⟨Z1359,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1359,Z1359⟩,⟨Z2255,(R (R Z5809 u115 115) u124 124),Z2255,Z2255⟩,⟨Z3375,Z6865,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7154,(R u65 Z25 65)⟩,⟨(R u7 Z719 7),(R Z4874 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1756,Z1756⟩,⟨Z2495,Z6031,Z2495,Z2495⟩⟩,⟨⟨Z291,Z3835,(R Z7394 u55 55),Z291⟩,⟨(R u84 Z948 84),(R Z5011 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1963,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1963,Z1963⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6284,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z453,(R Z4316 u93 93),Z7706,Z453⟩,⟨(R u71 Z1174 71),Z5264,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,(R (R Z5751 u120 120) u127 127),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6612,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4738 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1410 28),(R Z5387 u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2291 u124 124),(R (R (R Z5830 u109 109) u115 115) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7199,(R u1 Z41 1)⟩,⟨(R Z783 u32 32),(R Z4899 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1848 100),(R (R Z5545 u93 93) u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2551 121),Z6077,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3876,Z7474,(R u71 Z325 71)⟩,⟨(R Z1049 u23 23),(R (R Z5034 u109 109) u124 124),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1995 7),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6368,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z481,(R (R Z4427 u32 32) u96 96),Z7782,Z481⟩,⟨(R u121 Z1265 121),(R (R Z5289 u109 109) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z5770,Z2196,Z2196⟩,⟨(R u126 Z3209 126),Z6713,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R Z4783 u127 127),Z599,Z599⟩,⟨(R u62 Z1518 62),(R (R Z5423 u93 93) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2364 62),(R (R Z5852 u124 124) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3488,Z6937,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,Z7262,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z827 1),Z4955,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2726,Z6148,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z344 7),(R Z3996 u93 93),Z7546,(R u7 Z344 7)⟩,⟨Z1086,(R (R Z5055 u120 120) u127 127),Z1086,Z1086⟩,⟨Z2044,(R Z5711 u114 114),Z2044,Z2044⟩,⟨(R u121 Z2964 121),Z6440,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z506,(R (R (R Z4458 u32 32) u96 96) u120 120),Z506,Z506⟩,⟨Z1320,(R (R Z5311 u120 120) u127 127),Z1320,Z1320⟩,⟨Z2234,(R (R Z5790 u109 109) u114 114),Z2234,Z2234⟩,⟨Z3325,Z6784,Z3325,Z3325⟩⟩,⟨⟨Z652,(R (R (R Z4813 u32 32) u93 93) u96 96),Z652,Z652⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5458 u114 114),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2407,(R (R Z5870 u120 120) u127 127),Z2407,Z2407⟩,⟨Z3527,Z7006,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,Z7091,(R u1 Z12 1)⟩,⟨Z696,Z4859,Z696,Z696⟩,⟨Z1712,(R Z5491 u120 120),Z1712,Z1712⟩,⟨Z2465,Z6004,Z2465,Z2465⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,Z7364,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z901 84),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1928,Z1928⟩,⟨(R u62 Z2781 62),Z6244,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4228,Z7657,(R u65 Z418 65)⟩,⟨Z1125,(R (R Z5238 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R Z5737 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3081 28),(R Z6532 u55 55),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4652 u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1385,Z5366,Z1385,Z1385⟩,⟨(R Z2267 u36 36),(R (R Z5815 u120 120) u127 127),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3385,(R Z6873 u55 55),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7162 u55 55),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),(R (R Z4881 u109 109) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1777,(R (R (R (R Z5515 u32 32) u93 93) u96 96) u114 114),Z1777,Z1777⟩,⟨Z2501,Z6041,Z2501,Z2501⟩⟩,⟨⟨Z295,Z3854,Z7419,Z295⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5015 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1971,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z1971,Z1971⟩,⟨(R (R Z2877 u115 115) u127 127),Z6304,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨Z462,Z4328,Z7720,Z462⟩,⟨Z1198,(R Z5271 u114 114),Z1198,Z1198⟩,⟨Z2175,(R Z5756 u115 115),Z2175,Z2175⟩,⟨(R u126 Z3195 126),Z6644,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z576,(R Z4745 u114 114),Z576,Z576⟩,⟨Z1455,(R (R Z5396 u109 109) u127 127),Z1455,Z1455⟩,⟨Z2310,(R (R (R Z5835 u109 109) u120 120) u124 124),Z2310,Z2310⟩,⟨Z3446,(R Z6900 u55 55),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7211,(R u65 Z62 65)⟩,⟨Z799,(R Z4931 u114 114),Z799,Z799⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5559 u93 93) u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2579,Z6086,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z332 71),Z3880,(R Z7485 u55 55),(R u71 Z332 71)⟩,⟨(R Z1070 u93 93),Z5038,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2013 71),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6380,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,(R (R Z4432 u32 32) u96 96),Z7787,Z485⟩,⟨(R u121 Z1277 121),Z5294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R (R Z5776 u114 114) u120 120),Z2212,Z2212⟩,⟨(R (R Z3233 u55 55) u64 64),Z6731,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z606,(R Z4791 u109 109),Z606,Z606⟩,⟨(R u126 Z1545 126),(R (R Z5434 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),(R (R Z5857 u114 114) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z6953,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3756,Z7278,(R (R Z163 u3 3) u36 36)⟩,⟨(R u65 Z847 65),(R Z4965 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R (R (R Z5584 u93 93) u120 120) u124 124),Z1885,Z1885⟩,⟨(R Z2741 u55 55),Z6176,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R u71 Z364 71),Z4024,Z7572,(R u71 Z364 71)⟩,⟨Z1092,Z5212,Z1092,Z1092⟩,⟨(R u100 Z2061 100),(R Z5715 u124 124),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6468,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z518 u3 3),(R (R (R Z4464 u32 32) u96 96) u124 124),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1337 u92 92),(R Z5330 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2238,(R Z5796 u114 114),Z2238,Z2238⟩,⟨Z3333,Z6800,Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R Z4824 u93 93) u124 124),Z657,Z657⟩,⟨Z1659,Z5464,Z1659,Z1659⟩,⟨Z2415,Z5878,Z2415,Z2415⟩,⟨Z3548,Z7023,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7114,(R u1 Z16 1)⟩,⟨Z702,(R Z4863 u115 115),Z702,Z702⟩,⟨(R Z1734 u36 36),(R (R Z5497 u114 114) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2477 u64 64),Z6008,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z267,Z3806,Z7371,Z267⟩,⟨(R Z915 u114 114),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1936,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1936,Z1936⟩,⟨(R u62 Z2789 62),Z6268,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4262 u32 32) u96 96),Z7673,(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2138,(R (R Z5742 u114 114) u127 127),Z2138,Z2138⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6579,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4688 u114 114) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1389 u92 92),(R Z5374 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,(R Z5819 u109 109),Z2272,Z2272⟩,⟨Z3410,Z6886,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7173,(R u65 Z33 65)⟩,⟨Z762,(R Z4886 u120 120),Z762,Z762⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R (R (R Z5519 u32 32) u93 93) u96 96) u124 124),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2505,Z6052,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z304 7),Z3861,Z7440,(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5019 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1975,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2933 57),Z6316,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z470,(R (R (R Z4370 u32 32) u93 93) u96 96),Z7771,Z470⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R Z5276 u127 127),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨Z2185,(R Z5761 u109 109),Z2185,Z2185⟩,⟨(R u126 Z3200 126),Z6664,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z583,(R (R Z4771 u32 32) u96 96),Z583,Z583⟩,⟨Z1464,(R Z5402 u127 127),Z1464,Z1464⟩,⟨Z2320,(R (R Z5841 u114 114) u124 124),Z2320,Z2320⟩,⟨Z3456,Z6909,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z7227,(R u65 Z67 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R (R Z4939 u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2585,Z6108,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z336 7),Z3884,Z7508,(R u7 Z336 7)⟩,⟨Z1076,(R (R Z5044 u114 114) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6404,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z489,(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7793 u55 55),Z489⟩,⟨(R u28 Z1290 28),(R Z5299 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2222,(R (R Z5780 u115 115) u120 120),Z2222,Z2222⟩,⟨Z3317,Z6744,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4802,Z620,Z620⟩,⟨Z1565,(R (R (R Z5438 u32 32) u96 96) u115 115),Z1565,Z1565⟩,⟨(R u126 Z2393 126),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3762,Z7298,(R u100 Z182 100)⟩,⟨(R u65 Z854 65),(R (R Z4971 u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R Z5599 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2758,Z6192,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),(R Z4040 u120 120),Z7601,(R u71 Z368 71)⟩,⟨Z1105,(R (R (R Z5222 u32 32) u93 93) u96 96),Z1105,Z1105⟩,⟨(R Z2080 u120 120),(R Z5723 u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3019 57),Z6472,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z529,(R Z4524 u109 109),Z529,Z529⟩,⟨Z1341,(R (R Z5343 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2242,(R Z5800 u124 124),Z2242,Z2242⟩,⟨Z3351,Z6835,Z3351,Z3351⟩⟩,⟨⟨Z675,(R (R (R Z4830 u32 32) u96 96) u109 109),Z675,Z675⟩,⟨(R u1 Z1672 1),(R Z5468 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z5926,Z2423,Z2423⟩,⟨Z3569,(R Z7033 u55 55),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7141,(R u65 Z20 65)⟩,⟨(R u7 Z710 7),(R Z4868 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R (R Z5506 u120 120) u124 124),Z1743,Z1743⟩,⟨Z2487,Z6020,Z2487,Z2487⟩⟩,⟨⟨Z271,Z3828,Z7385,Z271⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5006 u114 114),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1953,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1953,Z1953⟩,⟨(R u126 Z2807 126),Z6272,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,Z4276,Z7682,Z436⟩,⟨(R u71 Z1167 71),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R (R Z5746 u115 115) u127 127),Z2151,Z2151⟩,⟨(R u62 Z3181 62),Z6592,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z561,(R Z4716 u124 124),Z561,Z561⟩,⟨Z1393,(R Z5381 u127 127),Z1393,Z1393⟩,⟨(R u100 Z2279 100),(R (R (R Z5825 u109 109) u114 114) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3424,Z6890,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7185,(R u1 Z37 1)⟩,⟨Z776,(R (R Z4892 u114 114) u124 124),Z776,Z776⟩,⟨(R Z1817 u115 115),(R (R Z5539 u93 93) u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2512 57),Z6067,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3868,Z7458,(R u71 Z318 71)⟩,⟨Z1032,(R Z5027 u124 124),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6336,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z477,(R Z4396 u93 93),Z7776,Z477⟩,⟨Z1235,Z5281,Z1235,Z1235⟩,⟨Z2189,(R (R Z5766 u109 109) u124 124),Z2189,Z2189⟩,⟨(R u126 Z3205 126),Z6692,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4778 u114 114),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1500,(R (R Z5417 u124 124) u127 127),Z1500,Z1500⟩,⟨(R u62 Z2356 62),(R Z5847 u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z6920,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z7244,(R u65 Z71 65)⟩,⟨(R u1 Z814 1),(R Z4949 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5574 u93 93) u114 114) u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6124,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z340 7),Z3976,Z7533,(R u7 Z340 7)⟩,⟨Z1080,(R (R Z5050 u115 115) u127 127),Z1080,Z1080⟩,⟨Z2030,(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6426,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z493,(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z7839 u55 55),Z493⟩,⟨(R u28 Z1302 28),(R (R Z5306 u115 115) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2228,(R Z5784 u124 124),Z2228,Z2228⟩,⟨Z3321,Z6760,Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4808 u115 115),Z625,Z625⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R (R Z5442 u32 32) u96 96) u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2402,(R (R (R Z5866 u115 115) u120 120) u124 124),Z2402,Z2402⟩,⟨Z3521,Z6987,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3776,Z7316,(R u100 (R u84 Z186 84) 100)⟩,⟨Z871,(R (R Z4977 u93 93) u124 124),Z871,Z871⟩,⟨Z1903,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1903,Z1903⟩,⟨Z2767,Z6210,Z2767,Z2767⟩⟩,⟨⟨Z387,Z4064,Z7618,Z387⟩,⟨Z1113,(R (R Z5229 u93 93) u114 114),Z1113,Z1113⟩,⟨(R u57 Z2091 57),(R (R Z5727 u109 109) u115 115),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3029 57),(R Z6492 u55 55),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z543,(R Z4548 u124 124),Z543,Z543⟩,⟨(R u28 Z1347 28),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,(R (R Z5805 u114 114) u124 124),Z2248,Z2248⟩,⟨Z3357,(R Z6855 u55 55),Z3357,Z3357⟩⟩,⟨⟨Z679,(R (R Z4834 u32 32) u96 96),Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5473 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5964,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3583,Z7049,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z7076,(R u1 Z5 1)⟩,⟨Z692,(R Z4853 u114 114),Z692,Z692⟩,⟨(R u65 Z1703 65),(R Z5481 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z5984,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,Z7339,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1923 u109 109),(R (R Z5608 u32 32) u96 96),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 Z2774 62),(R Z6232 u55 55),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4116 u124 124),Z7639,(R u1 Z405 1)⟩,⟨Z1121,(R (R Z5234 u93 93) u127 127),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z6516,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z548,(R Z4624 u109 109),Z548,Z548⟩,⟨Z1379,Z5363,Z1379,Z1379⟩,⟨Z2258,(R (R Z5810 u115 115) u127 127),Z2258,Z2258⟩,⟨Z3378,Z6869,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7158,(R u65 Z26 65)⟩,⟨(R u7 Z720 7),(R Z4875 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u114 114),(R (R (R Z5512 u32 32) u93 93) u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2498,Z6032,Z2498,Z2498⟩⟩,⟨⟨Z292,Z3837,Z7405,Z292⟩,⟨(R Z969 u115 115),Z5012,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1965,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1965,Z1965⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z6292 u55 55),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨Z456,(R (R Z4318 u32 32) u96 96),Z7712,Z456⟩,⟨(R u71 Z1175 71),(R Z5266 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,(R (R Z5752 u124 124) u127 127),Z2162,Z2162⟩,⟨(R u62 Z3192 62),(R Z6628 u55 55),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4740,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5388 u124 124),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2297,(R (R (R Z5831 u109 109) u115 115) u127 127),Z2297,Z2297⟩,⟨Z3441,Z6896,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7203,(R u1 Z42 1)⟩,⟨(R Z784 u32 32),(R (R Z4901 u120 120) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1849 100),(R (R Z5549 u93 93) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6079,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z326 71),Z3877,Z7475,(R u71 Z326 71)⟩,⟨Z1053,(R (R Z5035 u109 109) u127 127),Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6376,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z482,(R (R Z4428 u32 32) u96 96),Z7783,Z482⟩,⟨(R u121 Z1270 121),(R (R Z5290 u109 109) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z5771 u120 120),Z2198,Z2198⟩,⟨(R u126 Z3210 126),Z6723,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z600,(R Z4785 u93 93),Z600,Z600⟩,⟨(R u62 Z1519 62),(R Z5427 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2365 62),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3489,Z6940,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,(R Z7264 u55 55),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R Z4958 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2729,Z6160,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4000 u32 32) u96 96),Z7552,(R u71 Z361 71)⟩,⟨Z1087,(R (R Z5056 u124 124) u127 127),Z1087,Z1087⟩,⟨(R Z2052 u36 36),(R Z5712 u115 115),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6448 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z4460 u32 32) u96 96) u120 120),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1322,(R (R Z5312 u124 124) u127 127),Z1322,Z1322⟩,⟨Z2235,(R (R Z5791 u109 109) u115 115),Z2235,Z2235⟩,⟨Z3326,Z6787,Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z4816 u93 93),Z653,Z653⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5459 u115 115),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2409,(R (R Z5871 u124 124) u127 127),Z2409,Z2409⟩,⟨Z3545,(R Z7008 u55 55),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3608,Z7101,(R u1 Z13 1)⟩,⟨Z699,(R Z4860 u109 109),Z699,Z699⟩,⟨Z1717,(R Z5492 u124 124),Z1717,Z1717⟩,⟨Z2467,Z6005,Z2467,Z2467⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,Z7366,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z4987 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,(R (R (R Z5612 u32 32) u96 96) u115 115),Z1931,Z1931⟩,⟨(R u62 Z2783 62),Z6248,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4232 u114 114),(R Z7659 u55 55),(R u65 Z421 65)⟩,⟨Z1126,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1126,Z1126⟩,⟨(R Z2131 u109 109),(R Z5739 u114 114),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6572,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z553,(R Z4656 u115 115),Z553,Z553⟩,⟨Z1386,(R Z5368 u115 115),Z1386,Z1386⟩,⟨(R Z2268 u36 36),(R (R Z5816 u124 124) u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3386,Z6878,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7163,(R u65 Z30 65)⟩,⟨Z728,(R (R Z4882 u109 109) u127 127),Z728,Z728⟩,⟨Z1782,(R (R (R (R Z5516 u32 32) u93 93) u96 96) u115 115),Z1782,Z1782⟩,⟨Z2502,Z6043,Z2502,Z2502⟩⟩,⟨⟨Z296,Z3858,Z7428,Z296⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5016 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1972,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1972,Z1972⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),Z6308,(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z464,(R Z4340 u109 109),(R Z7722 u55 55),Z464⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z5273,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2177,(R Z5758 u120 120),Z2177,Z2177⟩,⟨(R u126 Z3197 126),(R Z6652 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z577,(R Z4749 u124 124),Z577,Z577⟩,⟨Z1458,(R Z5398 u115 115),Z1458,Z1458⟩,⟨Z2316,(R (R (R Z5836 u109 109) u120 120) u127 127),Z2316,Z2316⟩,⟨Z3447,Z6903,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7221,(R u65 Z63 65)⟩,⟨Z802,(R Z4932 u115 115),Z802,Z802⟩,⟨(R u100 Z1853 100),(R (R (R Z5560 u93 93) u109 109) u114 114),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2581 u52 52),Z6092,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3881,(R Z7487 u55 55),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1073 u93 93),(R Z5039 u120 120),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z6383,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,(R (R Z4434 u32 32) u96 96),Z7788,Z486⟩,⟨(R Z1282 u93 93),(R Z5295 u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2213,(R (R Z5777 u114 114) u124 124),Z2213,Z2213⟩,⟨(R Z3234 u64 64),Z6733,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z609,Z4792,Z609,Z609⟩,⟨(R u126 Z1546 126),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),(R (R Z5858 u114 114) u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z6955,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3757,Z7279,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u65 Z849 65),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1888,Z1888⟩,⟨Z2744,Z6180,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z365 71),(R Z4028 u114 114),Z7582,(R u71 Z365 71)⟩,⟨Z1101,(R Z5216 u114 114),Z1101,Z1101⟩,⟨(R u100 Z2067 100),(R Z5716 u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6469,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1338 u92 92),(R (R Z5332 u93 93) u109 109),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2239,(R Z5797 u115 115),Z2239,Z2239⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨Z661,(R (R Z4827 u32 32) u96 96),Z661,Z661⟩,⟨(R u1 Z1663 1),(R Z5465 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,Z5890,Z2417,Z2417⟩,⟨Z3550,Z7024,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7122,(R u1 Z17 1)⟩,⟨Z703,Z4864,Z703,Z703⟩,⟨(R Z1735 u36 36),(R (R Z5501 u115 115) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2480 u64 64),Z6012,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z268,Z3823,Z7379,Z268⟩,⟨Z917,Z5002,Z917,Z917⟩,⟨Z1937,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z6269,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4263 u32 32) u96 96),Z7674,(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R (R Z5243 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z5743 u115 115),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6580,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,(R Z4696 u115 115),Z557,Z557⟩,⟨(R Z1390 u92 92),(R Z5377 u115 115),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2273 100),(R (R Z5820 u109 109) u120 120),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7179,(R u65 Z34 65)⟩,⟨Z769,(R Z4887 u124 124),Z769,Z769⟩,⟨(R u100 Z1792 100),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2506,Z6056,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z306 7),Z3862,Z7455,(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5020 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1976,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1976,Z1976⟩,⟨(R u57 Z2938 57),Z6324,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z472,(R (R (R Z4372 u32 32) u93 93) u96 96),Z7772,Z472⟩,⟨(R u84 Z1209 84),(R Z5277 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2186,(R (R Z5762 u109 109) u114 114),Z2186,Z2186⟩,⟨(R u126 Z3201 126),(R Z6672 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z585,Z4774,Z585,Z585⟩,⟨Z1469,(R (R Z5406 u114 114) u124 124),Z1469,Z1469⟩,⟨Z2348,(R (R Z5842 u114 114) u127 127),Z2348,Z2348⟩,⟨Z3458,Z6911,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7232,(R u65 Z68 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z4942,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1857 100),(R (R Z5569 u93 93) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2586 u52 52),Z6112,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3885,Z7513,(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5045 u114 114) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6408,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z490,(R (R Z4442 u32 32) u96 96),(R Z7795 u55 55),Z490⟩,⟨(R u28 Z1291 28),(R (R Z5301 u114 114) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2224,(R (R Z5781 u115 115) u124 124),Z2224,Z2224⟩,⟨Z3318,Z6749,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4803,Z621,Z621⟩,⟨Z1566,(R (R Z5439 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u126 Z2394 126),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,Z6978,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3763,Z7301,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z856 65),(R Z4972 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1897,Z1897⟩,⟨Z2761,Z6200,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),(R Z4044 u124 124),(R Z7604 u55 55),(R u71 Z369 71)⟩,⟨Z1107,(R Z5224 u93 93),Z1107,Z1107⟩,⟨Z2083,(R Z5724 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6476,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z535,Z4528,Z535,Z535⟩,⟨(R u28 Z1342 28),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2243,(R Z5801 u127 127),Z2243,Z2243⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩,⟨⟨Z676,(R (R Z4831 u32 32) u96 96),Z676,Z676⟩,⟨Z1680,(R Z5470 u120 120),Z1680,Z1680⟩,⟨Z2432,(R Z5950 u55 55),Z2432,Z2432⟩,⟨Z3570,Z7038,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7142,(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z4869,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1749 100),(R (R Z5507 u120 120) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2488,(R Z6028 u55 55),Z2488,Z2488⟩⟩,⟨⟨Z288,Z3829,(R Z7387 u55 55),Z288⟩,⟨(R (R Z943 u3 3) u23 23),(R Z5007 u115 115),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1954,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z6276,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R Z4284 u109 109),Z7699,Z440⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R Z5747 u120 120),Z2157,Z2157⟩,⟨(R u62 Z3182 62),(R Z6597 u55 55),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4724 u120 120) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1397 28),(R Z5382 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,(R (R (R Z5826 u109 109) u114 114) u124 124),Z2281,Z2281⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7193,(R u1 Z38 1)⟩,⟨(R Z779 u32 32),(R (R Z4893 u114 114) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1845 100),(R (R Z5540 u93 93) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3873,(R Z7460 u55 55),(R u71 Z319 71)⟩,⟨(R Z1044 u23 23),(R (R Z5030 u109 109) u114 114),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1986 7),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),Z6340,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z478,(R Z4408 u93 93),Z7778,Z478⟩,⟨(R u57 Z1239 57),(R Z5283 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,(R (R Z5767 u109 109) u127 127),Z2190,Z2190⟩,⟨(R u126 Z3206 126),(R Z6700 u55 55),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4780,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1507 62),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2358 62),(R Z5848 u124 124),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z6923,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3738,Z7258,Z87⟩,⟨(R u1 Z817 1),(R Z4950 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6128,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z341 7),Z3986,Z7535,(R u7 Z341 7)⟩,⟨Z1081,(R Z5051 u120 120),Z1081,Z1081⟩,⟨Z2032,Z5708,Z2032,Z2032⟩,⟨(R u121 Z2961 121),Z6428,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,(R (R (R Z4450 u32 32) u96 96) u115 115),Z499,Z499⟩,⟨Z1305,(R Z5307 u120 120),Z1305,Z1305⟩,⟨Z2230,(R (R Z5786 u120 120) u124 124),Z2230,Z2230⟩,⟨Z3322,Z6761,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4810 u120 120),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1578 u23 23) u32 32),Z5455,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2403,(R (R (R Z5867 u115 115) u120 120) u127 127),Z2403,Z2403⟩,⟨Z3522,Z6988,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3778,Z7323,(R u100 (R u84 Z187 84) 100)⟩,⟨Z882,(R (R Z4978 u93 93) u127 127),Z882,Z882⟩,⟨Z1909,(R (R Z5604 u32 32) u96 96),Z1909,Z1909⟩,⟨Z2769,Z6212,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4072 u32 32) u96 96),Z7619,(R u1 Z389 1)⟩,⟨Z1114,(R (R Z5230 u93 93) u115 115),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z5729 u109 109) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z6500,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4560 u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u28 Z1349 28),(R (R Z5348 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,(R (R Z5806 u114 114) u127 127),Z2249,Z2249⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨Z680,(R (R (R Z4835 u32 32) u96 96) u120 120),Z680,Z680⟩,⟨(R u65 Z1695 65),Z5474,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5968,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3585,Z7059,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7078,(R u1 Z6 1)⟩,⟨Z693,(R Z4856 u120 120),Z693,Z693⟩,⟨(R u65 Z1704 65),(R (R Z5482 u109 109) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z5988,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,Z7347,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z4984 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6236,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z410,(R Z4120 u127 127),Z7654,Z410⟩,⟨Z1123,(R (R Z5236 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2119 121),(R Z5735 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z6520,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4632 u109 109) u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1381,Z5364,Z1381,Z1381⟩,⟨Z2261,(R Z5811 u120 120),Z2261,Z2261⟩,⟨Z3382,Z6870,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7159,(R u65 Z27 65)⟩,⟨(R u7 Z722 7),(R Z4876 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1765,Z1765⟩,⟨Z2499,Z6036,Z2499,Z2499⟩⟩,⟨⟨Z293,Z3839,Z7407,Z293⟩,⟨(R u84 Z999 84),(R Z5013 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1966,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1966,Z1966⟩,⟨(R (R Z2875 u120 120) u127 127),Z6296,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4319 u32 32) u96 96),Z7718,Z459⟩,⟨Z1177,Z5268,Z1177,Z1177⟩,⟨Z2166,Z5754,Z2166,Z2166⟩,⟨(R u62 Z3193 62),Z6632,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z573,Z4741,Z573,Z573⟩,⟨Z1449,(R Z5389 u127 127),Z1449,Z1449⟩,⟨Z2299,(R (R Z5832 u109 109) u120 120),Z2299,Z2299⟩,⟨Z3443,Z6897,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7204,(R u1 Z43 1)⟩,⟨Z795,(R (R Z4903 u124 124) u127 127),Z795,Z795⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5551 u93 93) u109 109),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2566,Z6080,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z328 71),Z3878,Z7476,(R u71 Z328 71)⟩,⟨Z1056,(R Z5036 u114 114),Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6377,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,(R (R Z4430 u32 32) u96 96),Z7784,Z483⟩,⟨(R u121 Z1271 121),(R (R Z5291 u109 109) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R Z5772 u124 124),Z2200,Z2200⟩,⟨Z3230,Z6725,Z3230,Z3230⟩⟩,⟨⟨Z602,(R (R Z4786 u32 32) u96 96),Z602,Z602⟩,⟨(R u62 Z1520 62),(R (R Z5432 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,Z6942,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3753,Z7266,Z141⟩,⟨(R u65 Z843 65),(R Z4960 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z5581 u93 93) u120 120),Z1871,Z1871⟩,⟨Z2738,(R Z6168 u55 55),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z362 71),Z4010,Z7553,(R u71 Z362 71)⟩,⟨Z1088,(R (R Z5195 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u100 Z2057 100),Z5713,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6452,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4462 u32 32) u96 96) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1331,(R (R Z5314 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2236,(R (R Z5793 u109 109) u120 120),Z2236,Z2236⟩,⟨Z3327,Z6789,Z3327,Z3327⟩⟩,⟨⟨Z654,(R (R Z4818 u93 93) u109 109),Z654,Z654⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5461 u120 120),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2412,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2412,Z2412⟩,⟨Z3546,Z7016,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,Z7103,(R u1 Z14 1)⟩,⟨Z700,Z4861,Z700,Z700⟩,⟨Z1720,(R (R Z5494 u114 114) u115 115),Z1720,Z1720⟩,⟨Z2472,Z6006,Z2472,Z2472⟩⟩,⟨⟨Z247,Z3803,Z7367,Z247⟩,⟨(R u84 Z904 84),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1934,(R (R Z5613 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u62 Z2786 62),Z6252,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4240,Z7661,(R u65 Z422 65)⟩,⟨Z1127,(R (R Z5240 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2136,(R (R Z5740 u114 114) u120 120),Z2136,Z2136⟩,⟨Z3124,Z6576,Z3124,Z3124⟩⟩,⟨⟨(R u28 Z554 28),(R Z4668 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1387,(R Z5370 u120 120),Z1387,Z1387⟩,⟨Z2269,(R (R Z5817 u109 109) u114 114),Z2269,Z2269⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7167,(R u65 Z31 65)⟩,⟨Z758,(R Z4883 u114 114),Z758,Z758⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R (R Z5517 u32 32) u93 93) u96 96),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2503,Z6044,Z2503,Z2503⟩⟩,⟨⟨Z297,Z3859,Z7430,Z297⟩,⟨(R u84 Z1008 84),Z5017,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1973,(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),Z1973,Z1973⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z6313,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z467,Z4344,Z7727,Z467⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R Z5274 u120 120),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨Z2180,(R Z5759 u124 124),Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z6656,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z579,Z4769,Z579,Z579⟩,⟨Z1459,(R Z5400 u120 120),Z1459,Z1459⟩,⟨Z2318,(R (R (R Z5837 u109 109) u124 124) u127 127),Z2318,Z2318⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7223,(R u65 Z64 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z4934 u120 120),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5561 u93 93) u109 109) u115 115),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2582 u52 52),(R Z6100 u55 55),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z334,Z3882,Z7495,Z334⟩,⟨(R Z1074 u93 93),(R Z5040 u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6392,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z487,(R (R Z4435 u32 32) u96 96),(R Z7790 u55 55),Z487⟩,⟨Z1288,(R Z5296 u124 124),Z1288,Z1288⟩,⟨Z2219,(R (R Z5778 u114 114) u127 127),Z2219,Z2219⟩,⟨(R (R Z3235 u55 55) u64 64),Z6739,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z611,(R Z4797 u124 124),Z611,Z611⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z5436 u32 32) u96 96),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u126 Z2390 126),(R (R Z5859 u114 114) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,Z6965,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3759,(R Z7282 u55 55),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u65 Z851 65),(R Z4968 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1893,Z1893⟩,⟨Z2749,Z6184,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z366 71),(R Z4032 u115 115),Z7598,(R u71 Z366 71)⟩,⟨Z1103,Z5218,Z1103,Z1103⟩,⟨(R u100 Z2069 100),(R Z5717 u109 109),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6470,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z522,(R (R (R Z4468 u32 32) u96 96) u127 127),Z522,Z522⟩,⟨Z1339,(R (R Z5341 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2240,Z5798,Z2240,Z2240⟩,⟨Z3337,Z6823,Z3337,Z3337⟩⟩,⟨⟨Z663,(R (R Z4828 u32 32) u96 96),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,Z5894,Z2418,Z2418⟩,⟨Z3566,(R Z7026 u55 55),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3620,Z7124,(R (R u1 Z18 1) u3 3)⟩,⟨Z704,(R Z4865 u120 120),Z704,Z704⟩,⟨(R u100 Z1739 100),(R (R Z5502 u115 115) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2482,Z6014,Z2482,Z2482⟩⟩,⟨⟨Z269,Z3826,Z7383,Z269⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5004 u109 109),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1948,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1948,Z1948⟩,⟨(R u62 Z2792 62),Z6270,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4264 u32 32) u96 96),Z7675,(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2147,(R (R Z5744 u115 115) u120 120),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6584,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4700 u115 115) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1391 u92 92),(R Z5379 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2275,(R (R Z5821 u109 109) u124 124),Z2275,Z2275⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7182,Z35⟩,⟨Z771,(R Z4888 u127 127),Z771,Z771⟩,⟨(R u100 Z1793 100),(R (R Z5534 u93 93) u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2507,Z6060,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3863,Z7456,(R u7 Z315 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5022,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1977,(R (R (R Z5633 u32 32) u96 96) u115 115),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6328,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,(R (R Z4390 u93 93) u109 109),Z7773,Z473⟩,⟨(R u84 Z1220 84),Z5278,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R (R Z5763 u109 109) u115 115),Z2187,Z2187⟩,⟨(R u126 Z3202 126),Z6680,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4776 u109 109),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1470,(R (R Z5410 u115 115) u124 124),Z1470,Z1470⟩,⟨(R u62 Z2351 62),(R (R Z5845 u115 115) u124 124),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3465,Z6912,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7234,(R u65 Z69 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z4944 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5570 u93 93) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2629,Z6116,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z338 7),Z3886,Z7516,(R u7 Z338 7)⟩,⟨Z1078,(R (R Z5046 u114 114) u127 127),Z1078,Z1078⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R (R Z4444 u32 32) u96 96),(R Z7822 u55 55),Z491⟩,⟨(R u28 Z1299 28),(R (R Z5302 u114 114) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2225,(R (R Z5782 u115 115) u127 127),Z2225,Z2225⟩,⟨Z3319,Z6755,Z3319,Z3319⟩⟩,⟨⟨Z623,Z4804,Z623,Z623⟩,⟨Z1569,(R (R (R Z5440 u32 32) u96 96) u120 120),Z1569,Z1569⟩,⟨(R Z2396 u109 109),(R (R Z5864 u115 115) u124 124),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3517,Z6983,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3764,Z7303,(R u84 Z184 84)⟩,⟨Z859,(R (R Z4974 u93 93) u115 115),Z859,Z859⟩,⟨Z1898,(R (R Z5601 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2764,Z6208,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),(R Z4048 u127 127),Z7606,(R u71 Z370 71)⟩,⟨Z1108,(R Z5226 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z5725 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6480,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4532 u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1343 28),(R (R Z5345 u32 32) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2245,(R (R Z5802 u114 114) u115 115),Z2245,Z2245⟩,⟨Z3353,Z6852,Z3353,Z3353⟩⟩,⟨⟨Z677,(R (R (R Z4832 u32 32) u96 96) u114 114),Z677,Z677⟩,⟨(R u65 Z1689 65),(R Z5471 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5956,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3581,Z7044,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7144 u55 55),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R Z4870 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1751 100),(R (R Z5508 u124 124) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2489,Z6029,Z2489,Z2489⟩⟩,⟨⟨Z289,Z3830,Z7388,Z289⟩,⟨(R u84 Z944 84),(R Z5009 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1957,(R (R Z5621 u32 32) u96 96),Z1957,Z1957⟩,⟨(R (R Z2821 u114 114) u120 120),Z6277,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z441,Z4288,Z7701,Z441⟩,⟨(R u71 Z1171 71),Z5261,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,(R Z5748 u124 124),Z2159,Z2159⟩,⟨(R u62 Z3183 62),(R Z6600 u55 55),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u28 Z563 28),Z4734,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z5383,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2283 100),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7196,(R u1 Z39 1)⟩,⟨Z780,(R (R Z4896 u115 115) u124 124),Z780,Z780⟩,⟨(R u100 Z1846 100),(R (R Z5541 u93 93) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2521 57),Z6071,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3874,Z7464,(R u71 Z321 71)⟩,⟨(R Z1046 u23 23),(R Z5032 u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1990 7),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z6348 u55 55),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z479,(R (R Z4416 u93 93) u124 124),Z7779,Z479⟩,⟨(R u57 Z1242 57),(R Z5284 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R Z5768 u114 114),Z2191,Z2191⟩,⟨(R u126 Z3207 126),(R Z6705 u55 55),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4781 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1509 62),(R Z5420 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2360 62),(R (R Z5850 u120 120) u124 124),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,Z7259,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R Z4951 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2719,Z6136,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z3990,(R Z7538 u55 55),(R u7 Z342 7)⟩,⟨Z1082,(R Z5052 u124 124),Z1082,Z1082⟩,⟨Z2033,(R Z5709 u109 109),Z2033,Z2033⟩,⟨(R u121 Z2962 121),Z6432,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,(R (R (R Z4452 u32 32) u96 96) u115 115),Z500,Z500⟩,⟨Z1313,(R Z5308 u124 124),Z1313,Z1313⟩,⟨Z2232,(R (R Z5787 u120 120) u127 127),Z2232,Z2232⟩,⟨Z3323,Z6773,Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4811 u124 124),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1579 u23 23),(R Z5456 u109 109),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2404,(R (R (R Z5868 u115 115) u124 124) u127 127),Z2404,Z2404⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7326,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z4980 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1919 u109 109),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2770,Z6216,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z392 1),Z4082,Z7620,(R u1 Z392 1)⟩,⟨Z1116,(R Z5231 u93 93),Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R (R Z5730 u109 109) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),Z6508,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4568 u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1350 28),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2252,(R Z5807 u115 115),Z2252,Z2252⟩,⟨Z3372,Z6858,Z3372,Z3372⟩⟩,⟨⟨Z683,(R (R (R Z4836 u32 32) u96 96) u124 124),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5475 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5972,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7089,(R u1 Z7 1)⟩,⟨Z695,(R Z4857 u124 124),Z695,Z695⟩,⟨Z1706,(R Z5488 u114 114),Z1706,Z1706⟩,⟨Z2463,Z5996,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,Z7349,(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,(R (R (R Z4985 u32 32) u96 96) u114 114),Z895,Z895⟩,⟨Z1925,(R (R Z5610 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6240,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4204 u32 32) u96 96),Z7656,(R u65 Z415 65)⟩,⟨Z1124,(R (R Z5237 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R Z5736 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6524,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4644 u109 109) u124 124),Z551,Z551⟩,⟨Z1384,(R Z5365 u109 109),Z1384,Z1384⟩,⟨(R Z2266 u36 36),(R (R Z5814 u120 120) u124 124),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3384,Z6871,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7160,(R u65 Z28 65)⟩,⟨(R u7 Z723 7),(R (R Z4877 u109 109) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1776,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1776,Z1776⟩,⟨Z2500,Z6040,Z2500,Z2500⟩⟩,⟨⟨Z294,Z3841,Z7417,Z294⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5014,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1968,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1968,Z1968⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6300,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z461,(R (R Z4320 u32 32) u96 96),Z7719,Z461⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨Z2171,(R Z5755 u114 114),Z2171,Z2171⟩,⟨(R (R u62 Z3194 62) u64 64),Z6636,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z574,Z4744,Z574,Z574⟩,⟨Z1450,(R Z5390 u109 109),Z1450,Z1450⟩,⟨Z2306,(R (R Z5833 u109 109) u124 124),Z2306,Z2306⟩,⟨Z3445,Z6898,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,Z7209,(R u1 Z45 1)⟩,⟨Z797,(R (R Z4924 u32 32) u96 96),Z797,Z797⟩,⟨(R u100 Z1851 100),(R (R Z5557 u93 93) u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2567,Z6084,Z2567,Z2567⟩⟩,⟨⟨(R u71 Z329 71),Z3879,(R Z7478 u55 55),(R u71 Z329 71)⟩,⟨Z1062,(R Z5037 u115 115),Z1062,Z1062⟩,⟨(R u71 Z2012 71),(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z6379,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z484,(R (R Z4431 u32 32) u96 96),(R Z7786 u55 55),Z484⟩,⟨(R u121 Z1276 121),(R Z5292 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5773 u127 127),Z2207,Z2207⟩,⟨(R (R Z3232 u55 55) u64 64),Z6726,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z605,Z4789,Z605,Z605⟩,⟨(R u126 Z1544 126),(R (R Z5433 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2368 62),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3495,Z6950,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3754,Z7267,(R (R Z162 u3 3) u20 20)⟩,⟨(R u65 Z845 65),(R Z4963 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5582 u93 93) u124 124),Z1879,Z1879⟩,⟨(R Z2740 u55 55),Z6172,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4020 u109 109),Z7561,(R u71 Z363 71)⟩,⟨Z1090,(R (R Z5209 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2058,(R Z5714 u120 120),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6460,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z517 u3 3),(R (R (R Z4463 u32 32) u96 96) u124 124),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1336 u92 92),(R (R (R Z5327 u32 32) u93 93) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2237,(R (R Z5794 u109 109) u124 124),Z2237,Z2237⟩,⟨Z3328,Z6790,Z3328,Z3328⟩⟩,⟨⟨Z655,(R (R Z4820 u93 93) u114 114),Z655,Z655⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5462 u124 124),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2413,Z5874,Z2413,Z2413⟩,⟨Z3547,Z7022,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7112,(R u1 Z15 1)⟩,⟨Z701,(R Z4862 u114 114),Z701,Z701⟩,⟨Z1729,(R Z5495 u114 114),Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z6007,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z259,Z3805,(R Z7369 u55 55),Z259⟩,⟨Z907,(R (R (R Z4989 u32 32) u96 96) u124 124),Z907,Z907⟩,⟨Z1935,(R (R (R Z5614 u32 32) u96 96) u120 120),Z1935,Z1935⟩,⟨(R u62 Z2787 62),Z6260,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4248 u124 124),Z7667,(R u65 Z424 65)⟩,⟨Z1128,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1128,Z1128⟩,⟨Z2137,(R (R Z5741 u114 114) u124 124),Z2137,Z2137⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6577,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z555,(R (R Z4684 u114 114) u120 120),Z555,Z555⟩,⟨(R Z1388 u92 92),(R Z5371 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2270 100),(R (R Z5818 u109 109) u115 115),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7169 u55 55),(R u65 Z32 65)⟩,⟨Z759,(R Z4884 u115 115),Z759,Z759⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R (R Z5518 u32 32) u93 93) u96 96) u120 120),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2504,Z6047,Z2504,Z2504⟩⟩,⟨⟨Z298,Z3860,Z7438,Z298⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5018 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1974,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),Z1974,Z1974⟩,⟨(R (R Z2904 u52 52) u64 64),Z6315,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z469,Z4356,Z7770,Z469⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5275 u124 124),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2183,(R Z5760 u127 127),Z2183,Z2183⟩,⟨(R u126 Z3199 126),Z6660,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z581,(R Z4770 u93 93),Z581,Z581⟩,⟨Z1461,(R Z5401 u124 124),Z1461,Z1461⟩,⟨Z2319,(R (R Z5840 u114 114) u120 120),Z2319,Z2319⟩,⟨Z3454,Z6906,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7226 u55 55),(R u65 Z66 65)⟩,⟨(R Z806 u79 79),(R Z4935 u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1855 100),(R (R Z5562 u93 93) u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2584 u52 52),Z6104,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3883,Z7506,(R u7 Z335 7)⟩,⟨(R Z1075 u93 93),(R Z5041 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2019 71),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R Z6400 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z488,(R (R Z4436 u32 32) u96 96),Z7791,Z488⟩,⟨(R u28 Z1289 28),(R Z5297 u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2220,(R Z5779 u115 115),Z2220,Z2220⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z6742,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z615,(R (R Z4800 u32 32) u96 96),Z615,Z615⟩,⟨Z1553,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z6967,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3760,Z7287,(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u65 Z853 65),(R Z4969 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R Z5598 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2757,Z6188,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z367 71),Z4036,Z7599,(R u71 Z367 71)⟩,⟨Z1104,(R Z5220 u124 124),Z1104,Z1104⟩,⟨(R u100 Z2074 100),(R Z5719 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3018,Z6471,Z3018,Z3018⟩⟩,⟨⟨Z523,Z4516,Z523,Z523⟩,⟨(R Z1340 u92 92),(R (R Z5342 u32 32) u96 96),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2241,(R Z5799 u120 120),Z2241,Z2241⟩,⟨Z3341,Z6833,Z3341,Z3341⟩⟩,⟨⟨Z666,(R (R Z4829 u32 32) u96 96),Z666,Z666⟩,⟨(R u1 Z1668 1),(R Z5467 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2420,Z5910,Z2420,Z2420⟩,⟨Z3568,Z7031,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3627,Z7139,(R u65 Z19 65)⟩,⟨(R u7 Z707 7),(R Z4866 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),(R Z5504 u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2485,Z6016,Z2485,Z2485⟩⟩,⟨⟨Z270,Z3827,Z7384,Z270⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5005,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1950,(R (R Z5618 u32 32) u96 96),Z1950,Z1950⟩,⟨(R u126 Z2806 126),Z6271,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4274,(R Z7677 u55 55),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2149,(R (R Z5745 u115 115) u124 124),Z2149,Z2149⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6589,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4708 u115 115) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1392 u92 92),(R Z5380 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2277 100),(R (R Z5822 u109 109) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3422,Z6889,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z7184,(R u1 Z36 1)⟩,⟨Z773,(R (R Z4891 u114 114) u120 120),Z773,Z773⟩,⟨(R u100 Z1796 100),(R Z5535 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2509 57),Z6065,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),Z3866,Z7457,(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1023,Z5025,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z5634 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6332,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z476,(R (R Z4392 u93 93) u109 109),(R Z7775 u55 55),Z476⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5279 u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2188,(R (R Z5765 u109 109) u120 120),Z2188,Z2188⟩,⟨(R u126 Z3203 126),(R Z6688 u55 55),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z594,Z4777,Z594,Z594⟩,⟨Z1472,(R (R Z5415 u120 120) u124 124),Z1472,Z1472⟩,⟨(R u62 Z2354 62),(R (R Z5846 u115 115) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z6913,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7242,(R u65 Z70 65)⟩,⟨Z811,Z4945,Z811,Z811⟩,⟨(R u100 Z1859 100),(R (R Z5571 u93 93) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2633,Z6120,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z339 7),Z3974,Z7518,(R u7 Z339 7)⟩,⟨Z1079,(R (R Z5049 u115 115) u124 124),Z1079,Z1079⟩,⟨Z2024,(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127),Z2024,Z2024⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z492,(R (R (R Z4446 u32 32) u96 96) u114 114),Z7837,Z492⟩,⟨(R u28 Z1300 28),(R (R Z5305 u115 115) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2226,(R Z5783 u120 120),Z2226,Z2226⟩,⟨Z3320,Z6758,Z3320,Z3320⟩⟩,⟨⟨Z624,(R Z4807 u114 114),Z624,Z624⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2401,(R (R Z5865 u115 115) u127 127),Z2401,Z2401⟩,⟨Z3519,Z6986,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3775,Z7314,(R u100 Z185 100)⟩,⟨Z864,(R (R Z4976 u93 93) u120 120),Z864,Z864⟩,⟨Z1900,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1900,Z1900⟩,⟨Z2766,Z6209,Z2766,Z2766⟩⟩,⟨⟨Z386,Z4058,Z7612,Z386⟩,⟨Z1110,(R (R Z5227 u93 93) u109 109),Z1110,Z1110⟩,⟨(R u57 Z2089 57),(R (R Z5726 u109 109) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4536 u115 115),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1346 28),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2246,(R (R Z5804 u114 114) u120 120),Z2246,Z2246⟩,⟨Z3355,Z6853,Z3355,Z3355⟩⟩,⟨⟨Z678,(R (R (R Z4833 u32 32) u96 96) u115 115),Z678,Z678⟩,⟨(R u65 Z1692 65),(R Z5472 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5960,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3582,Z7047,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7148,(R u65 Z23 65)⟩,⟨(R u7 Z716 7),(R Z4871 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2493,Z6030,Z2493,Z2493⟩⟩,⟨⟨Z290,Z3833,Z7392,Z290⟩,⟨(R u84 Z945 84),(R Z5010 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1960,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1960,Z1960⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6279,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z452,(R Z4296 u115 115),(R Z7704 u55 55),Z452⟩,⟨(R u71 Z1172 71),(R Z5262 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R (R Z5750 u120 120) u124 124),Z2160,Z2160⟩,⟨(R u62 Z3190 62),Z6604,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z564,(R Z4737 u93 93),Z564,Z564⟩,⟨(R u28 Z1404 28),(R Z5385 u115 115),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2286 100),(R (R Z5828 u109 109) u115 115),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7198,(R u1 Z40 1)⟩,⟨(R Z782 u32 32),(R (R Z4897 u115 115) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5543 u93 93) u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2550 121),Z6076,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3875,Z7468,(R u71 Z322 71)⟩,⟨(R Z1047 u23 23),(R (R Z5033 u109 109) u120 120),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z6360,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z480,(R (R Z4420 u93 93) u127 127),(R Z7781 u55 55),Z480⟩,⟨(R u57 Z1248 57),(R (R Z5286 u109 109) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z5769 u115 115),Z2194,Z2194⟩,⟨(R u126 Z3208 126),(R Z6708 u55 55),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4782 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1510 62),(R Z5422 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2362 62),(R (R Z5851 u120 120) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3473,Z6928,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,Z7261,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z825 1),(R (R Z4953 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5578 u93 93) u115 115) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2725,Z6146,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z343 7),Z3992,Z7540,(R u7 Z343 7)⟩,⟨Z1084,(R (R Z5054 u120 120) u124 124),Z1084,Z1084⟩,⟨Z2038,Z5710,Z2038,Z2038⟩,⟨(R u121 Z2963 121),Z6436,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,(R (R Z4456 u32 32) u96 96),Z503,Z503⟩,⟨Z1319,(R (R Z5310 u120 120) u124 124),Z1319,Z1319⟩,⟨Z2233,(R (R Z5788 u124 124) u127 127),Z2233,Z2233⟩,⟨Z3324,Z6775,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4812 u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),Z5457,(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2405,(R (R Z5869 u120 120) u124 124),Z2405,Z2405⟩,⟨Z3525,Z7005,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7328,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z4981 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1921 u109 109),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2771,Z6220,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z398 1),(R Z4104 u115 115),(R Z7622 u55 55),(R u1 Z398 1)⟩,⟨Z1118,(R (R Z5232 u93 93) u120 120),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R (R Z5731 u109 109) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),Z6510,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z546,(R Z4572 u115 115),Z546,Z546⟩,⟨Z1358,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2254,(R (R Z5808 u115 115) u120 120),Z2254,Z2254⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R (R Z4837 u32 32) u96 96) u127 127),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5479 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3591,Z7064,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40388 ok40388)
