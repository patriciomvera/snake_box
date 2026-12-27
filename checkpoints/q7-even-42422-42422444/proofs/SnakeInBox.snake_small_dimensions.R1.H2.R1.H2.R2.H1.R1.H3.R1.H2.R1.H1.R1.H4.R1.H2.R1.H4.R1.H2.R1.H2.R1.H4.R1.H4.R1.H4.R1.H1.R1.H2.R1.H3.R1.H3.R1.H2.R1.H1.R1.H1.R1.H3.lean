import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31776 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 819740901202378780) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931139) (lf 9150422830154240180278) (lf 13758931139) (lf 13758931139)) (node (lf 66527500754985) (lf 7010555462912068419604) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 614411) (lf 1080962875676033076) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 8412553059507934543912) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960038027404) (lf 1026932872340865100) (lf 120960038027404) (lf 120960038027404)) (node (lf 203416228479026) (lf 8781559988681230073878) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 46732801155093) (lf 136348502524010) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 1026943867457142880) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 8191237164420267802660) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394327) (lf 9371765728147973521432) (lf 119307817394327) (lf 119307817394327)) (node (lf 991287) (lf 819754095341912116) (lf 991287) (lf 991287)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 891817186803892286) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 810731504870522904) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1008892085552283676) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371927874227233570870) (lf 1630279) (lf 1630279)) (node (lf 925803) (lf 972858889278717972) (lf 925803) (lf 925803))) (node (node (lf 918828891648401540) (lf 1116994971229945914) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 954855487093506088) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 17181909208) (lf 792718202181648410) (lf 17181909208) (lf 17181909208))) (node (node (lf 99516339626117) (lf 6641584554839210524696) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 8265060173910305767468) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930391) (lf 1117018059967381604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522845) (lf 8781623047872106397734) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 8412679151501408124952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 918833287144243252) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018385) (lf 6125012663782550487052) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 8191327254005001420868) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 1026906486007955484) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 7527046293573482151976) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564253833) (lf 8412670162993851039802) (lf 14564253833) (lf 14564253833)) (node (lf 110620845065368920025317422) (lf 8191075027137100775446) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695879) (lf 1008923973335646294) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 9371927866530652176424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249067257) (lf 792721500716531744) (lf 17249067257) (lf 17249067257))) (node (node (lf 84023517546404981246148614) (lf 7822194189957278826520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080961229026328720) (lf 8855401020266358947884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 6051198663690790535176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 972870984980430890) (lf 3326251) (lf 3326251))) (node (node (lf 1279038238836817932) (lf 9371972893730832941080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341815) (lf 963869283418030132) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 7969786150348663422988) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 8191327257303536304202) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 954857688062918700) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 810740299017388072) (lf 100616656707747) (lf 100616656707747)) (node (lf 113263389532354) (lf 9150666026733141884986) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584211049) (lf 792716004769005590) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805715081) (lf 1080987064931844192) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1080956277062713384) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1117010363385987158) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 909815091028377632) (lf 3178761) (lf 3178761))) (node (node (lf 2214797335) (lf 8486313005409049673752) (lf 2214797335) (lf 2214797335)) (node (lf 103366241058964) (lf 8855473077860397006892) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832853197) (lf 747672311913824264) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 8781560002974881234992) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 9150341751067296202780) (lf 4228128799) (lf 4228128799)) (node (lf 516129) (lf 1026919678201331764) (lf 516129) (lf 516129)) (node (lf 61029942616135) (lf 675621313334919188) (lf 61029942616135) (lf 61029942616135)) (lf 3260783)))) (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 123705863905425) (lf 7822257242551085383708) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182403) (lf 9150503894947532996662) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642281) (lf 855765298430066708) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 9371783751342576058408) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 1080976068272013388) (lf 5436465227) (lf 5436465227)) (node (lf 2039991) (lf 8191327228716233981974) (lf 2039991) (lf 2039991))) (node (node (lf 86321931657363) (lf 6198808653873847435288) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 8412535047308448284716) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 9150621011627589025888) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 8265060162915189489688) (lf 119307280490633) (lf 119307280490633)) (node (lf 991285) (lf 7822257255745224917044) (lf 991285) (lf 991285)) (node (lf 123710025195735) (lf 7231790286609372577804) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211601) (lf 909831585313407038) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 963853892201398296) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1026906484061798428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 8486529194683838267446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 925797) (lf 8191327227616722354196) (lf 925797) (lf 925797))) (node (node (lf 647185) (lf 1144026464598868044) (lf 647185) (lf 647185)) (node (lf 96768366002340) (lf 8043744278822639026216) (lf 96768366002340) (lf 96768366002340)) (node (lf 1071978770998051014) (lf 9150593983432754987092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181671612) (lf 855768598575562778) (lf 17181671612) (lf 17181671612))) (node (node (lf 7822122132367603810436) (lf 7895963151853741735960) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703081) (lf 8855355984270085161004) (lf 7583703081) (lf 7583703081)) (node (lf 15101272277) (lf 9372063007504822370404) (lf 15101272277) (lf 15101272277)) (node (lf 3227941) (lf 7969786166841337839658) (lf 3227941) (lf 3227941))) (node (node (lf 120409073868947) (lf 9371909843336049639448) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466222637226) (lf 7896161325630509187124) (lf 104466222637226) (lf 104466222637226)) (node (lf 1585320401457315920) (lf 7969687071156861091852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359067) (lf 8781560015069509140550) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 1144000076319801372) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 8855211866882985787432) (lf 125906229436549) (lf 125906229436549)) (node (lf 13289160840) (lf 981886980462428218) (lf 13289160840) (lf 13289160840)) (node (lf 132507192058063) (lf 7969741119849947774998) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 117656804737110) (lf 1140957193) (lf 1140957193)) (node (lf 95669055742114) (lf 8855446054063609479208) (lf 95669055742114) (lf 95669055742114)) (node (lf 1531270608053633044) (lf 8412724221582542372950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018081) (lf 8781442900588476366880) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782161559) (lf 8412490000317058220056) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 8855419034664868462636) (lf 3557187619) (lf 3557187619)) (node (lf 1558295504352788506) (lf 7010438362724686807048) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 7969849220534656024624) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638235) (lf 1143997876692402200) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341871) (lf 8412697181293080428596) (lf 8523341871) (lf 8523341871)) (node (lf 6913024035) (lf 7969849200743446724620) (lf 6913024035) (lf 6913024035)) (node (lf 3539297) (lf 118754235842640) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9739988966106397196292) (lf 1116987274648551468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 6863008542915004121128) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 855766397941694486) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 9372026945722454507560) (lf 103915728511141) (lf 103915728511141)) (node (lf 12617996333166656897046) (lf 8855446081551400173658) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3293449) (lf 1071944679627030560) (lf 3293449) (lf 3293449))) (node (node (lf 5972893719) (lf 9371756720948718764056) (lf 5972893719) (lf 5972893719)) (node (lf 3691307031) (lf 1116987273641803820) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 792708308187611144) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1071953475720052784) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 774704904928591900) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1035926877456089140) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 123156108083344) (lf 918820093004709916) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369674949) (lf 9150539923744552026166) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044840) (lf 7453367392674450538516) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 112709673787525) (lf 1026920779659116598) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751766537) (lf 8486421100596199784488) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 9372062994310682837068) (lf 5302214727) (lf 5302214727)) (node (lf 1892567) (lf 6125039693076896153626) (lf 1892567) (lf 1892567))) (node (node (lf 117108525670547) (lf 7822122132363240767512) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 9371765739143089799212) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 1144037459111002208) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 8191210143922015158310) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711134356) (lf 8265096191712208519192) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 991273) (lf 9150422829054728552500) (lf 991273) (lf 991273)) (node (lf 140202833862863) (lf 7969660049559096819724) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342673) (lf 1071961172301447230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 9150620974244193681436) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430036163) (lf 9371972910223507357750) (lf 14430036163) (lf 14430036163)) (node (lf 827437) (lf 5903651740395191353366) (lf 827437) (lf 827437))) (node (node (lf 385055) (lf 1035944471588290644) (lf 385055) (lf 385055)) (node (lf 96768365985928) (lf 963862686348263464) (lf 96768365985928) (lf 96768365985928)) (node (lf 101553901350691461298487312) (lf 9150611997831264501844) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210015244632126) (lf 972862187813601306) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7822230220957885309060) (lf 756688307395821592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 8265096202707324796972) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564368537) (lf 1117024657037197418) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 7969849217236121141290) (lf 3227943) (lf 3227943))) (node (node (lf 119859250946194) (lf 8486511163792654336024) (lf 119859250946194) (lf 119859250946194)) (node (lf 12685107381) (lf 8486457135990288580660) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179297) (lf 7305631306099873546252) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490139) (lf 8191327255104513048646) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 963862688294420520) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 6862999535715749363752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 8486529196882861523002) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452495) (lf 7010528442413815775254) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 1035947767908483083) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 1026913081131565096) (lf 1417261) (lf 1417261)) (node (lf 120960776315076) (lf 1026938369899003990) (lf 120960776315076) (lf 120960776315076)) (node (lf 3187075) (lf 7969849211738563002400) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 9371720692151699734552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840787) (lf 1008900881645305900) (lf 3959840787) (lf 3959840787)) (node (lf 121510733373595) (lf 7010483398720960593928) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 7969876242132420296752) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 6715371533333206204444) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 9371927873127721943092) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 909804095912099852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3228009) (lf 999917871512141912) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11342520453) (lf 954862086109429812) (lf 11342520453) (lf 11342520453)) (node (lf 8486322024707362447494) (lf 8043600163634562908200) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 8781505945485701529622) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 1144039658738401380) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 7822230229749414133804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564384967) (lf 9150612001129799385178) (lf 14564384967) (lf 14564384967)) (node (lf 3326221) (lf 999887085186564128) (lf 3326221) (lf 3326221))) (node (node (lf 5972893717) (lf 7896026202248525037592) (lf 5972893717) (lf 5972893717)) (node (lf 12819292311) (lf 6863008549512073887796) (lf 12819292311) (lf 12819292311)) (node (lf 8265136760400524181660) (lf 8781505937789120135176) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178821) (lf 999895881279586352) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 7527082315773431414812) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1080962874132480052) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 7010483405318030360596) (lf 131407143297191) (lf 131407143297191)) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 756688309341978648) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 9150548930943806783542) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181262891) (lf 7969885233938512265236) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835717) (lf 1080963973643681803) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832169) (lf 7896161319033439420456) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 8855401042256591503444) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 8486204919017992585240) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 9371783753541599313964) (lf 12819226795) (lf 12819226795)) (node (lf 14564384981) (lf 8855473108646722584676) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 8191246172719034187814) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 8043699249423435006004) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621479630) (lf 6493929530858903093260) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490133) (lf 999903577860980798) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 810733703893778460) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 9150666010240467468316) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 1144014369366818870) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574827) (lf 6493974572352735019030) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 1080980466318344203) (lf 1187975) (lf 1187975)) (node (lf 58827831894059) (lf 8412697174696010661928) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 9371981933915436531796) (lf 6107619411) (lf 6107619411)) (node (lf 17114718399) (lf 8191102054232423186464) (lf 17114718399) (lf 17114718399))) (node (node (lf 47830836387863) (lf 6641602569237720039448) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030800529) (lf 9150539918246993887276) (lf 132503030800529) (lf 132503030800529)) (node (lf 136904298930329) (lf 5460866824533992112136) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162411) (lf 909820588586516522) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 8486529178191163850776) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 8043744285419708792884) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191840) (lf 7969759128750899150860) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293535) (lf 8781650087062056714310) (lf 3293535) (lf 3293535)))) (node (node (node (lf 319495) (lf 1116985075625295912) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 8043591156435308150824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 9371972912422530613306) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144046262788145326) (lf 7305703369191469744150) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5436219409) (lf 1026943869403299936) (lf 5436219409) (lf 5436219409)) (node (lf 3020251149) (lf 1035920280386322472) (lf 3020251149) (lf 3020251149)) (node (lf 990910679573102740) (lf 8855473100950141190230) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260675) (lf 882793493264105504) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 7822230218754297856024) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 8855464070661142249516) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960977551514) (lf 7969732104954111623176) (lf 120960977551514) (lf 120960977551514)) (node (lf 3391803) (lf 8781541988576371720240) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 8412471988117571960860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139650796044462) (lf 8855446060660679245876) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876132) (lf 972854492306014220) (lf 1876132) (lf 1876132)) (lf 3457387))) (node (node (node (lf 6198790635083801870468) (lf 1035926879402246196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782949) (lf 819747498272145448) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1008918473831350348) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663541424) (lf 8781541974282720559126) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1220629) (lf 1117019160485757030) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 1144034160576118874) (lf 14967038103) (lf 14967038103)) (node (lf 3260687) (lf 7969759141945038684196) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 8486322012608304431128) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421721) (lf 8043600170231632674868) (lf 3691421721) (lf 3691421721)) (node (lf 69825498701911) (lf 5534689831825006821388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 882809987549134910) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777241) (lf 8486313007608072929308) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 9372062981116543303732) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 8191075026037589147668) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 8855256896282189807644) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295802051) (lf 8412634131997808754742) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642341) (lf 792714903646765076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 1116991672695062580) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 8486340035802906968104) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 9150611993433217990732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089209) (lf 972859988790345750) (lf 2089209) (lf 2089209))) (node (node (lf 46732801187861) (lf 139647037456490) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 9371756731943835041836) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 8855464099248444571744) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 972867686445547556) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 7822257240352062128152) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120623145) (lf 8855256909476329340980) (lf 8120623145) (lf 8120623145)) (node (lf 105785658228184424664121374) (lf 6272559594774731063308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 8781541996272953114686) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 810731499300257803) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 8855446047466539712540) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687883331) (lf 8486511180285328752694) (lf 56630687883331) (lf 56630687883331)) (node (lf 876645) (lf 999880487445594132) (lf 876645) (lf 876645))) (node (node (lf 918828892453732493) (lf 954875280248963148) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 8855392010868080934952) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 7969786158045244817434) (lf 2105565) (lf 2105565))) (node (node (lf 117110136348821) (lf 6715371531134182948888) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 8412634126500250615852) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 1144039658134257764) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244321) (lf 999890383721447462) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 963853890255241240) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 8855355988668131672116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490135) (lf 1071964470836527172) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7822194198753371848744) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564237449) (lf 8486457139288823463994) (lf 14564237449) (lf 14564237449)) (node (lf 110621361578709332567638062) (lf 720658410730946582) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 1026938371845161046) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 8412724196293774934056) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531272257522516036) (lf 8855419057754612645974) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17249067249) (lf 7969786161343779700768) (lf 17249067249) (lf 17249067249))) (node (node (lf 84023517546408279848181766) (lf 7895981166252251250712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961229026295952) (lf 9150548925446248644652) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558297154224275530) (lf 7010429355525432049672) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 8781623050071129653290) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305586188) (lf 9150620972045170425880) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228341791) (lf 9150548929844295155764) (lf 4228341791) (lf 4228341791)) (node (lf 6778806307) (lf 8781442889593360089100) (lf 6778806307) (lf 6778806307)) (node (lf 3440993) (lf 972888577166475338) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1630343) (lf 963864887317676076) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 8855247895680004816936) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860593524939) (lf 9372062984415078187066) (lf 119860593524939) (lf 119860593524939)) (node (lf 7584211025) (lf 8781442895090918227990) (lf 7584211025) (lf 7584211025))) (node (node (lf 11879456905) (lf 1117015861950873696) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059301) (lf 1116985074618548264) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232641470535) (lf 9150666042126304673878) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 7969903254934091546656) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 810731502924365848) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 7969759126551875895304) (lf 14832853149) (lf 14832853149)) (node (lf 3244351) (lf 972874282441506864) (lf 3244351) (lf 3244351))) (node (node (lf 6375612447) (lf 9371702679952213475356) (lf 6375612447) (lf 6375612447)) (node (lf 4228259873) (lf 8855464075059188760628) (lf 4228259873) (lf 4228259873)) (node (lf 61029942616103) (lf 7969669061156398088212) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 88521156264080) (lf 8412553052910864777244) (lf 88521156264080) (lf 88521156264080)) (node (lf 14295867589) (lf 8412670160794827784246) (lf 14295867589) (lf 14295867589)) (node (lf 13282196226605860044900) (lf 7969849205141493235732) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 7822338313941447966760) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1117004865827848268) (lf 5436465223) (lf 5436465223)) (node (lf 2089191) (lf 972859989864153110) (lf 2089191) (lf 2089191))) (node (node (lf 99516071190675) (lf 6346382606463792283672) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 819749697295401004) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 9371981940512506298464) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 792724800862027814) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394313) (lf 8412634115505134338072) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557105689) (lf 8412553066105004310580) (lf 3557105689) (lf 3557105689)) (node (lf 140202833862875) (lf 7305577262904345001996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244369) (lf 972881979022901310) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 981868290710913048) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 8855464061865049227292) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504854511622) (lf 1026920777712959542) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 925773) (lf 972858890352525332) (lf 925773) (lf 925773))) (node (node (lf 253963) (lf 963886877550231636) (lf 253963) (lf 253963)) (node (lf 792726454291169416) (lf 8265105207707556298792) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192781) (lf 8486529211176512684116) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089087) (lf 891797395594592282) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957885309074) (lf 8264898033328603856920) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136904298930389) (lf 1117019159479009382) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309861) (lf 8781442906086034505770) (lf 3309861) (lf 3309861))) (node (node (lf 102265051635858) (lf 8265123213309972791320) (lf 102265051635858) (lf 102265051635858)) (node (lf 104466222637210) (lf 8043735278220454035508) (lf 104466222637210) (lf 104466222637210)) (node (lf 1585320401457315872) (lf 6125039685380314759180) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 999907975236288582) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 810740300963545128) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 9150359772062875484200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14497136776) (lf 8412724206189379584058) (lf 14497136776) (lf 14497136776)) (node (lf 132507192058031) (lf 8191102048734865047574) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 102266259734699) (lf 9150593959243499175976) (lf 102266259734699) (lf 102266259734699)) (node (lf 1531272257522401300) (lf 8855446079352376918102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17248952545) (lf 7231979448788838760480) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782145171) (lf 8486276976612030644248) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 7969669054559328321544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326257) (lf 8191210149419573297200) (lf 3326257) (lf 3326257))) (node (node (lf 121506840682651) (lf 9150666008041444212760) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341855) (lf 981883681927544884) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 8191210129628363997196) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 1071975465952673872) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740061023700435124228) (lf 1144008872412823596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 7527091329569755938856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 9150539935839179931724) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 7969849206241004863510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 1117018059967332359) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 9372062974519473537064) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 9150593986731289870426) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 8191327234213792120864) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 6863008534118911098904) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 1144008871808679980) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 8781442887394336833544) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 8191327243009885143088) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209916567371814) (lf 7969687075554907602964) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 8486466144289054965814) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860028456) (lf 882786896194338836) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766629) (lf 918826690074476584) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 1892535) (lf 6493974574551758274586) (lf 1892535) (lf 1892535))) (node (node (lf 117110136283283) (lf 7895909108658213191704) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 8412553061706957799468) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 9150666047623862812768) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 855775195645329446) (lf 3277083) (lf 3277083))) (node (node (lf 972861642219094152) (lf 8412670144302153367576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 991257) (lf 9371783757939645825076) (lf 991257) (lf 991257)) (node (lf 122610245099727) (lf 8191020978444014092300) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375445) (lf 8191327250706466537534) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 1035911484024225803) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 9371981903129110954012) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 8855473083357955145782) (lf 15503777987) (lf 15503777987)) (node (lf 630829) (lf 7010456384819777716246) (lf 630829) (lf 630829))) (node (node (lf 647199) (lf 1035944469373550603) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8855401018067335692328) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 9371972926716181774420) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 210015244501054) (lf 738678306798600224) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1237015) (lf 8855193843688383250456) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 8412670155297269645356) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762026649) (lf 1144046255204073578) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260711) (lf 855777394668585002) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 1008889886529028120) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 954862084163272756) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 7969714092754625363980) (lf 141302345490593) (lf 141302345490593)) (node (lf 3539291) (lf 972886378143219782) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 1008898684568207400) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 7527082322370501181480) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1026922976736215098) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144046262788341966) (lf 765694405394120726) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435957257) (lf 119855827992666) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 8855464068462118993960) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960776315028) (lf 8855464093750886432854) (lf 120960776315028) (lf 120960776315028)) (node (lf 3195139) (lf 8191210140623480274976) (lf 3195139) (lf 3195139))) (node (node (lf 963870386017198214) (lf 6715425574329711493144) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 7969714090555602108424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178809) (lf 891809488611885104) (lf 3178809) (lf 3178809))) (node (node (lf 103914654638221) (lf 7822176177757792567324) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866551) (lf 8412724202890844700724) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778560549) (lf 8781559983183671934988) (lf 6778560549) (lf 6778560549)) (node (lf 3309929) (lf 8781650096957661364312) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10268844169) (lf 963869285364187188) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 8264961092519480180776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448837) (lf 981896876067078220) (lf 5436448837) (lf 5436448837)) (node (lf 17181843694) (lf 891795194960723990) (lf 17181843694) (lf 17181843694))) (node (node (lf 10403094675) (lf 126452897759334) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580123788) (lf 7896017206044386557996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311441649815) (lf 1035947768177016922) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 8781650066171335786528) (lf 3162383) (lf 3162383))) (node (node (lf 2214797321) (lf 8043600154838469885976) (lf 2214797321) (lf 2214797321)) (node (lf 12282290327) (lf 7527091336166825705524) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 8781650074967428808752) (lf 3195205) (lf 3195205))) (node (node (lf 2214846493) (lf 8043591149838238384156) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 1116991671688314932) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 7305631310497920057364) (lf 15503777959) (lf 15503777959)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 756688302966505483) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8412697168098940895260) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 981884781439172662) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 891794097059708948) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 1116992772206690358) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 8265096200508301541416) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 9150548947436481200212) (lf 7449862223) (lf 7449862223)) (node (lf 8121032793) (lf 7969732114849716273178) (lf 8121032793) (lf 8121032793))) (node (node (lf 99516071190661) (lf 702645111867277336) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043093) (lf 9150621013826612281444) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391773) (lf 999890383050244134) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 9150539907251877609496) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 8265060178308352278580) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621446862) (lf 7969669056758351577100) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3539285) (lf 8781650082664010203198) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 819740903148535836) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 6641602578033813061672) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 7010483406417541988374) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 1117009264881107028) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 981877084857778216) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839151123) (lf 1080980466318524500) (lf 5839151123) (lf 5839151123)) (node (lf 17114587327) (lf 7010528447911373914144) (lf 17114587327) (lf 17114587327))) (node (node (lf 47832447000599) (lf 6715389545532692463640) (lf 47832447000599) (lf 47832447000599)) (node (lf 797232803100295312) (lf 8412679162496524402732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711884953) (lf 7969624018563054534664) (lf 16711884953) (lf 16711884953)) (node (lf 3195179) (lf 7969903260431649685546) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 1026904285038542872) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 8265105214304626065460) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564941984) (lf 7305703363693911605260) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 1071965570348154950) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1144006673389568040) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 8264952085320225423400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 9371981919621785370682) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762097385646) (lf 792716003158392854) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8855473075661373751336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7969876233336327274528) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 7896017195049270280216) (lf 1677910037) (lf 1677910037)) (node (lf 12617949348) (lf 9150611975841031946284) (lf 12617949348) (lf 12617949348)) (node (lf 122060489179290) (lf 738665112659066888) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440955) (lf 909823887121399856) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615890572) (lf 8486258964412544385052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139650796011694) (lf 9150593965840568942644) (lf 139650796011694) (lf 139650796011694)) (node (lf 15369535652) (lf 1071933684510949388) (lf 15369535652) (lf 15369535652)) (lf 3506539))) (node (node (node (lf 106507) (lf 98963160465415) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 8855256902879259574312) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 9150593979034708475980) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181843632) (lf 909809593470238742) (lf 17181843632) (lf 17181843632))) (node (node (lf 46732801122323) (lf 1117019159478976523) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 8486313016404165951532) (lf 3288719403) (lf 3288719403)) (node (lf 14430036119) (lf 9372026973210245202010) (lf 14430036119) (lf 14430036119)) (node (lf 3293455) (lf 7969786163542802956324) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 819738702179123224) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623157) (lf 8264961099116549947444) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701903) (lf 5682263784414951669772) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260743) (lf 7453376422963449479230) (lf 3260743) (lf 3260743))) (node (node (lf 6509830173) (lf 810733701947621404) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 7822257256844736544822) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 6493992585651732906004) (lf 57731273498665) (lf 57731273498665)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 9150404801462079504412) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369543875) (lf 918834386655871030) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 7969786154746709934100) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 42333143965709) (lf 1144013270459334708) (lf 42333143965709) (lf 42333143965709)) (node (lf 2751782921) (lf 8855274917277769089064) (lf 2751782921) (lf 2751782921)) (node (lf 120960037978252) (lf 9371972922318135263308) (lf 120960037978252) (lf 120960037978252)) (node (lf 2040039) (lf 82470352060438) (lf 2040039) (lf 2040039))) (node (node (lf 46732801122309) (lf 1117024658043895920) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243499) (lf 6863008545114027376684) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 9150612004428334268512) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 8781623046772594769956) (lf 3227927) (lf 3227927))) (node (node (lf 88520954912905) (lf 8412553050711841521688) (lf 88520954912905) (lf 88520954912905)) (node (lf 434217) (lf 9150404814656219037748) (lf 434217) (lf 434217)) (node (lf 105785658228184424395685918) (lf 6493920523659648335884) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342667) (lf 909831583702794302) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 819738704125280280) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 9371954881531346681884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027664488512300269574) (lf 1008906379203444790) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 876621) (lf 81370840432660) (lf 876621) (lf 876621))) (node (node (lf 918828892453707908) (lf 1035940071326973963) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 9150539916047970631720) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 1008922871877861460) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 7231979445490303877146) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283269) (lf 7527028270378879615000) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288703017) (lf 8486421102795223040044) (lf 3288703017) (lf 3288703017)) (node (lf 16711885015) (lf 9150666049822886068324) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 8781650069469870669862) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 8855401009271242670104) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 9150503893848021368884) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689952801) (lf 7010456379322219577356) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277145) (lf 7969903275824812474438) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 85770967531548) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8412490009113151242280) (lf 125906229502117) (lf 125906229502117)) (node (lf 14497136836) (lf 954865382698156090) (lf 14497136836) (lf 14497136836)) (node (lf 110621361578709332299202606) (lf 8781370837496880168982) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 113261375783046) (lf 1035945571099918422) (lf 113261375783046) (lf 113261375783046)) (node (lf 102815948431523) (lf 8486511172588747358248) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522515988) (lf 9150566962934502342742) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17249067233) (lf 8191147090228696973344) (lf 17249067233) (lf 17249067233))) (node (node (lf 84023517546408279781031942) (lf 8043555118842196099096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961228892078224) (lf 8412697176895033917484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1558297154224275482) (lf 7969660047360073564168) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 1071950177185366058) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397525) (lf 1080947480969691160) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341883) (lf 9371909858729212428340) (lf 8523341883) (lf 8523341883)) (node (lf 7181492323) (lf 7231979437793722482700) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 8781623067663315697738) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 1008900883591462956) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 9150395800859894513704) (lf 127005875314855) (lf 127005875314855)) (node (lf 119860459299010) (lf 8412670172889455689804) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584210993) (lf 7305766419586253045782) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879587985) (lf 1117015860944044043) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1144006672785424424) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 9372026971011221946454) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 999887084515360800) (lf 3227913) (lf 3227913))) (node (node (lf 1677910025) (lf 8855247886883911794712) (lf 1677910025) (lf 1677910025)) (node (lf 4228309031) (lf 9371981911925203976236) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 7010555456314998652936) (lf 15101305045) (lf 15101305045)) (node (lf 3277119) (lf 999895880608383024) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 2080595991) (lf 2080595991)) (node (lf 401441) (lf 9150611980239078457396) (lf 401441) (lf 401441)) (node (lf 57731273252903) (lf 6125012668180596998164) (lf 57731273252903) (lf 57731273252903)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 123156108116120) (lf 9371783744745506291740) (lf 123156108116120) (lf 123156108116120)) (node (lf 15369609413) (lf 954863183674900534) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040680) (lf 855765300040679444) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81000834017446539126980612) (lf 981884783385329718) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 7896125290236420390952) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1144026463994724428) (lf 6376005711) (lf 6376005711)) (node (lf 2089175) (lf 8781623039076013375510) (lf 2089175) (lf 2089175))) (node (node (lf 117108257235091) (lf 6641530511643681980440) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 8855256905078282829868) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 1080987063388291168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 8781442903887011250214) (lf 3162395) (lf 3162395))) (node (node (lf 720660063086346376) (lf 9150503878454858579992) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120606745) (lf 8486340042399976734772) (lf 8120606745) (lf 8120606745)) (node (lf 123710025162959) (lf 7453151215494289850380) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260753) (lf 999903577189777470) (lf 3260753) (lf 3260753)))) (node (node (node (lf 873787397950718084) (lf 1008889888475185176) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 9150611967044938924060) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 8855464076158700388406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 925741) (lf 8781650059574266019860) (lf 925741) (lf 925741))) (node (node (lf 385035) (lf 1008922873824018516) (lf 385035) (lf 385035)) (node (lf 92919873962120) (lf 8412679160297501147176) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396644407632502292496) (lf 1026937270387376212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438225983) (lf 909811792493494298) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230218758660702340) (lf 8412471985918548705304) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 9371864818334892130348) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622493337) (lf 9150666050922397696102) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162407) (lf 7305766430581369323562) (lf 3162407) (lf 3162407))) (node (node (lf 119857237680274) (lf 9371927857734559154200) (lf 119857237680274) (lf 119857237680274)) (node (lf 103366643761306) (lf 8265096207105371308084) (lf 103366643761306) (lf 103366643761306)) (node (lf 12986944728738332016672) (lf 6493974566855176880140) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440987) (lf 108858631127110) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 819747500218302504) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 9371720700947792756776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14497120392) (lf 1008908578226700346) (lf 14497120392) (lf 14497120392)) (node (lf 140203907735759) (lf 747680008495218710) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957261) (lf 1144031962157006934) (lf 5435957261) (lf 5435957261)) (node (lf 102266125508770) (lf 9371954888128416448552) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510599237781) (lf 9150593984532266614870) (lf 121510599237781) (lf 121510599237781)) (node (lf 1157564758855909600) (lf 7305766425083811184672) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 819738705199775878) (lf 8855211858086892765208) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691405347) (lf 8412724198492798189612) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350219) (lf 8191029983444245594120) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375413) (lf 855780693203468336) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 9372062965723380514840) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 8855419039062914973748) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 855760901994168332) (lf 7047258181) (lf 7047258181)) (node (lf 3457383) (lf 122052770775120) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061028098481635332) (lf 819754097288069172) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 7822239234749645635624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448843) (lf 8412679180088710447180) (lf 5436448843) (lf 5436448843)) (node (lf 7584161873) (lf 8191210135125922136086) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511117) (lf 6715425585324827770924) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967054551) (lf 1026940568922259546) (lf 14967054551) (lf 14967054551)) (node (lf 3178765) (lf 972865487422292000) (lf 3178765) (lf 3178765))) (node (node (lf 2214797333) (lf 7527091320773662916632) (lf 2214797333) (lf 2214797333)) (node (lf 105015642742935) (lf 9150666019036560490540) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 7969849198544423469064) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 972874283515314224) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 6715425576528734748700) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 9150620987438333214772) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 6125039689778361270292) (lf 16040911047) (lf 16040911047)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 136348502523915) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 954848890023739420) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 963870382929657910) (lf 15369543813) (lf 15369543813)) (node (lf 7449960547) (lf 7969876226739257507860) (lf 7449960547) (lf 7449960547))) (node (node (lf 112711552868493) (lf 1035927976698888203) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112224777) (lf 8855355982071061905448) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 8412679184486756958292) (lf 7449731147) (lf 7449731147)) (node (lf 1761463) (lf 7010483408616565243930) (lf 1761463) (lf 1761463))) (node (node (lf 86321931657349) (lf 8264843990133075312664) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 837764095804915756) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498008) (lf 9372026976508780085344) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3293467) (lf 8781505954281794551846) (lf 3293467) (lf 3293467))) (node (node (lf 972865490711134344) (lf 8486457120597125791768) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11511308763640348606488) (lf 7822338320538517733428) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1008928926708973774) (lf 666609717644263436) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391829) (lf 972881980096708670) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 1116976279532273688) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1080949679992946716) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843527) (lf 1080963973644107830) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 7969687076654419230742) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 116557293109332) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 9150548923247225389096) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 17249067247) (lf 7010510433512864399392) (lf 17249067247) (lf 17249067247))) (node (node (lf 30238247673875) (lf 9150341748868272947224) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833321) (lf 8486457131592242069548) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950553) (lf 1144050653250650218) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 7969885246033140170794) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 9150593950447406153752) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 9150539922645040398388) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564942040) (lf 7969732107153134878732) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162463) (lf 8781623065464292442182) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 1035920280117379083) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 7822230227550390878248) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 8855464078357723643962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144046262788341934) (lf 765694407004733462) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288604689) (lf 1117012563415990362) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 9150611973642008690728) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551593620) (lf 9150611998930776129622) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227907) (lf 855771897110446112) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 6862999526919656341528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187605) (lf 9371954890327439704108) (lf 3557187605) (lf 3557187605)) (node (lf 122060556427466) (lf 8191075019440519381000) (lf 122060556427466) (lf 122060556427466)) (node (lf 3277113) (lf 7969885249331675054128) (lf 3277113) (lf 3277113))) (node (node (lf 8117414157133615939732) (lf 7895963154052764991516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015844192430) (lf 8486511179185817124916) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134550210374361710628) (lf 972854491232206860) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342697) (lf 1071975465952804952) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11342585993) (lf 1008905281637974068) (lf 11342585993) (lf 11342585993)) (node (lf 1384489) (lf 8412535045109425029160) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663541424) (lf 7969885235038023893014) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10403111059) (lf 126450951569419) (lf 10403111059) (lf 10403111059)) (node (lf 846771849111306380) (lf 8043591158634331406380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14967038151) (lf 1080983764853407834) (lf 14967038151) (lf 14967038151)) (node (lf 3211535) (lf 1071944679627227168) (lf 3211535) (lf 3211535))) (node (node (lf 5972959257) (lf 8264961083723387158552) (lf 5972959257) (lf 5972959257)) (node (lf 104465886920854) (lf 7822239241346715402292) (lf 104465886920854) (lf 104465886920854)) (node (lf 53332690034775) (lf 972852292208951304) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 1071953475720249392) (lf 3162439) (lf 3162439))) (node (node (lf 6509830175) (lf 8264952078723155656732) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 1144013269855191092) (lf 13624729795) (lf 13624729795)) (node (lf 130857387475110) (lf 720657309608706068) (lf 130857387475110) (lf 130857387475110)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 774702707851493400) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 981870487788011548) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 909808493958610964) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774704907479523460) (lf 1144014369970962486) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766601) (lf 8412670153098246389800) (lf 7046766601) (lf 7046766601)) (node (lf 13893198023) (lf 981901274113589332) (lf 13893198023) (lf 13893198023)) (node (lf 206716307046488) (lf 7969759136447480545306) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 117108257235077) (lf 9150287705672744402968) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226791) (lf 7896125292435443646508) (lf 12819226791) (lf 12819226791)) (node (lf 119311441764505) (lf 9371981942711529554020) (lf 119311441764505) (lf 119311441764505)) (node (lf 3440925) (lf 8191327237512327004198) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 8043744270026546003992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8412634130898297126964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144036915530088654) (lf 675616916899020812) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3359063) (lf 1071961172301643838) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 954848891969896476) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 6715389554328785485864) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564253893) (lf 9372062982216054931510) (lf 14564253893) (lf 14564253893)) (node (lf 69826438324327) (lf 7305631311597431685142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 1144030862645379156) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 8855419032465845207080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 7010555469509138186272) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 6862963498122637312024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026328744) (lf 8486466138791496826924) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9150593986187843240088) (lf 5534689829625983565832) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3244331) (lf 909820590197129258) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635348) (lf 8855464059666025971736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 851282596235411612) (lf 8412679166894570913844) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1153045214564909216) (lf 7453277316283856453644) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3342687) (lf 972888576092667978) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 810742499986800684) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 8412526037910170271784) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 1080966172667363386) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144045712428351662) (lf 7969786155846221561878) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 1035951066443415563) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 9150620980841263448104) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 9371981935014948159574) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 8191237162221244547104) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 8264952076524132401176) (lf 48929945346069) (lf 48929945346069)) (node (lf 12617949332) (lf 9371972904725949218860) (lf 12617949332) (lf 12617949332)) (node (lf 15101305051) (lf 6494001586253917896712) (lf 15101305051) (lf 15101305051)) (node (lf 3473723) (lf 7969903263730184568880) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 756690506419077148) (lf 2214846491) (lf 2214846491)) (node (lf 1144019321196298414) (lf 9371954894725486215220) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369535652) (lf 5903633724897170210836) (lf 15369535652) (lf 15369535652)) (lf 3162479))) (node (node (node (lf 221195) (lf 98965107064884) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 9150404808059149271080) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960038027460) (lf 9371954907919625748556) (lf 120960038027460) (lf 120960038027460)) (node (lf 811091) (lf 7969903249436533407766) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 1144040758250029158) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 810742498040643628) (lf 3288719399) (lf 3288719399)) (node (lf 999917878962077846) (lf 9372063002007264231514) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3326223) (lf 7969849213937586257956) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507029) (lf 8855256894083166552088) (lf 119307280507029) (lf 119307280507029)) (node (lf 450601) (lf 8412535051706494795828) (lf 450601) (lf 450601)) (node (lf 69825498701855) (lf 5903624713299868942348) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293511) (lf 891817185193279550) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 9150395794262824747036) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021381) (lf 8412553067204515938358) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642343) (lf 738671709728833556) (lf 66528037642343) (lf 66528037642343)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 9371765730346996776988) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 8855355989767643299894) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 792714905257377812) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42333143932933) (lf 1144013269854748683) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046766631) (lf 9150422822457658785832) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 9150621000632472748108) (lf 1695823) (lf 1695823)) (node (lf 2040023) (lf 1071939182068891670) (lf 2040023) (lf 2040023))) (node (node (lf 83418980840614172431630340) (lf 1144050653854679160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 8855473106447699329120) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7010555472807673069606) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394325) (lf 9371783742546483036184) (lf 119307817394325) (lf 119307817394325)) (node (lf 434201) (lf 9371765743541136310324) (lf 434201) (lf 434201)) (node (lf 105785658223678075989245982) (lf 7010429357724455305228) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178833) (lf 7969903271426765963326) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 954846692946640920) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8486529180390187106332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 9150593966940080570422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 876589) (lf 1071938082557263892) (lf 876589) (lf 876589))) (node (node (lf 253969) (lf 1117004866834595916) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 9371900844932887904296) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 8855446078252865290324) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 7969849208440028119066) (lf 1810621) (lf 1810621))) (node (node (lf 6641530511650192507012) (lf 7822176175558769311768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703085) (lf 918828889097732140) (lf 7583703085) (lf 7583703085)) (node (lf 14564384921) (lf 9372026978707803340900) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 792726998274670634) (lf 3195173) (lf 3195173))) (node (node (lf 120409073885339) (lf 9150548914451132366872) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 9371864822732938641460) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 7305604284502109274124) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342681) (lf 909835983359918150) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 774711501998358568) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760544960648) (lf 8855401027962940342330) (lf 118760544960648) (lf 118760544960648)) (node (lf 140203907735783) (lf 7305658333195195957270) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 1035945568885194763) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 1008898682622050344) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12544182333624451366932) (lf 9371927891819419615318) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249018097) (lf 792721502327144480) (lf 17249018097) (lf 17249018097))) (node (node (lf 100615582834835) (lf 8264916047727113371672) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 981879283881033772) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224209946) (lf 5903633718300100444168) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 855780691592855600) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397517) (lf 1116976278525526040) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341879) (lf 8265123228703135580212) (lf 8523341879) (lf 8523341879)) (node (lf 6913024067) (lf 7453340366678639755276) (lf 6913024067) (lf 6913024067)) (node (lf 3514795) (lf 1071967769371410506) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79790579942186610048679940) (lf 1035922479140667403) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 9371756729744811786280) (lf 100617059360931) (lf 100617059360931)) (node (lf 119860593516738) (lf 954875278302806092) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856913489) (lf 7453340372176197894166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 792721505079361672) (lf 1144037459715145824) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915460059277) (lf 9150666016837537234984) (lf 103915460059277) (lf 103915460059277)) (node (lf 12617996333166656897094) (lf 9372062999808240975958) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3260681) (lf 87967910199328) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 9150395792063801491480) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309015) (lf 1080958476085968940) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 7969786148149640167432) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 96764003221552) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 4228112411) (lf 4228112411)) (node (lf 175926021586976) (lf 9371972909123995729972) (lf 175926021586976) (lf 175926021586976)) (node (lf 56631493189671) (lf 7010456383720266088468) (lf 56631493189671) (lf 56631493189671)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 123156108116112) (lf 8412634117704157593628) (lf 123156108116112) (lf 123156108116112)) (node (lf 13758931077) (lf 8855392018564662329398) (lf 13758931077) (lf 13758931077)) (node (lf 13282196222757368004648) (lf 8781505944386189901844) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 95117487743109) (lf 1008906381149601846) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727649128485) (lf 8412634124301227360296) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 2089143) (lf 1071939182069088278) (lf 2089143) (lf 2089143))) (node (node (lf 99516339626131) (lf 6862891440528599253016) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 1117015860944126048) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 7969849215037097885734) (lf 3195163) (lf 3195163))) (node (node (lf 7969714099905612644488) (lf 7896161310237346398232) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 335897) (lf 837768493851426868) (lf 335897) (lf 335897)) (node (lf 140202833862871) (lf 666609716033650700) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293521) (lf 104460584615998) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1089541) (lf 1026904286984699928) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 9371972895929856196636) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893165251) (lf 9150611981338590085174) (lf 13893165251) (lf 13893165251)) (node (lf 827469) (lf 1071938082557460500) (lf 827469) (lf 827469))) (node (node (lf 385031) (lf 1026937272333533268) (lf 385031) (lf 385031)) (node (lf 96768366002312) (lf 8486466136592473571368) (lf 96768366002312) (lf 96768366002312)) (node (lf 12396716465226540220432) (lf 8855464092651374805076) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 210015244632158) (lf 7969903251635556663322) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 7822230220957683957892) (lf 8486258962213521129496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 7896161321232462676012) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885013) (lf 9372063008604333998182) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 855777393057972266) (lf 3211559) (lf 3211559))) (node (node (lf 119859250954395) (lf 8412724187497681911832) (lf 119859250954395) (lf 119859250954395)) (node (lf 104466155389082) (lf 8412670159695316156468) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401054597152) (lf 7010483400919983849484) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473755) (lf 1071965570347958342) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 954855489039663144) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 6715425583125804515368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 8781397859094644441110) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731785) (lf 1144031961552699403) (lf 2214731785) (lf 2214731785)) (node (lf 102266259726498) (lf 8486529186987256873000) (lf 102266259726498) (lf 102266259726498)) (node (lf 119311307415701) (lf 8486529212276024311894) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 855771895499833376) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 9150359763266782461976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959840803) (lf 8486511174787770613804) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 7969687068957837836296) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 8781505959779352690736) (lf 3391797) (lf 3391797))) (node (node (lf 121506572230805) (lf 6641584557038233780252) (lf 121506572230805) (lf 121506572230805)) (node (lf 96114251522628260181950494) (lf 9150566944242804670516) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258149) (lf 891789699013197836) (lf 7047258149) (lf 7047258149)) (node (lf 3178857) (lf 130849266532432) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740061028098951421958) (lf 918833289090400308) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322021408760414342) (lf 7896026211044618059816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 963882477557563468) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 855766399552307222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570224147) (lf 1117018059967332363) (lf 5570224147) (lf 5570224147)) (node (lf 846773498580123812) (lf 7527082324569524437036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610110881943) (lf 8855464095949909688410) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 8781623044573571514400) (lf 3293453) (lf 3293453))) (node (node (lf 1677893641) (lf 7822239225953552613400) (lf 1677893641) (lf 1677893641)) (node (lf 12819292327) (lf 9372062976718496792620) (lf 12819292327) (lf 12819292327)) (node (lf 14832738461) (lf 8191210127429340741640) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 8781623053369664536624) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 6862999529118679597084) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9371981916323250487348) (lf 5033746499) (lf 5033746499)) (node (lf 16040911015) (lf 6493974571253223391252) (lf 16040911015) (lf 16040911015)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645113813434392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8855392004271011168284) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 8855401025763917086774) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960491) (lf 891794095449096212) (lf 7449960491) (lf 7449960491))) (node (node (lf 112710479093893) (lf 100064618692662) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 9150503887250951602216) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 963886875604074580) (lf 6375989319) (lf 6375989319)) (node (lf 1144050660230742198) (lf 7305631313796454940698) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 99516339658901) (lf 8412417942723020161048) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509781) (lf 9372063005305799114848) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326235) (lf 7969885243834116915238) (lf 3326235) (lf 3326235))) (node (node (lf 972865490711117960) (lf 954846691000483864) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1531963) (lf 7896125296833490157620) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 8781316788803793485836) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3424597) (lf 8781623061066245931070) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 1143997877296545816) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 1116978477548781596) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 1116992771199942710) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929895) (lf 6125039690877872898070) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 1080980466318344199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 9371909852132142661672) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 17249067199) (lf 7969741125347505913888) (lf 17249067199) (lf 17249067199))) (node (node (lf 30238650343447) (lf 9371702677753190219800) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 954857686116761644) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272217) (lf 9372063014101892137072) (lf 15101272217) (lf 15101272217)) (node (lf 3326247) (lf 891806191687614506) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 9371954879332323426328) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 9371900851529957670964) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764448) (lf 6494019602851450667020) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277151) (lf 999907975907491910) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1080956277062172683) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 7896017203845363302440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 9150611983537613340730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 7010555464011580047382) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436088337) (lf 1144034161180262490) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 9371972902526925963304) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960574849172) (lf 9371972927815693402198) (lf 120960574849172) (lf 120960574849172)) (node (lf 3252619) (lf 8781505950983259668512) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 1026915280154820652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060556427418) (lf 6125057697579801018376) (lf 122060556427418) (lf 122060556427418)) (node (lf 3359035) (lf 891809490222497840) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939724) (lf 8264898035527627112476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139650796044470) (lf 1008905279691817012) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876164) (lf 1071933684510752780) (lf 1876164) (lf 1876164)) (node (lf 3441003) (lf 1071978764487688286) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11342651529) (lf 1026919680147488820) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663461) (lf 8486322021404397453352) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 8412724216084984234060) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175186096) (lf 891795196571336726) (lf 16175186096) (lf 16175186096))) (node (node (lf 84672462880915) (lf 1080990361923141643) (lf 84672462880915) (lf 84672462880915)) (node (lf 846773498580074636) (lf 8264952087519248678956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976533143) (lf 1117012562409242714) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 747687705076613156) (lf 3244303) (lf 3244303))) (node (node (lf 5972893705) (lf 8412535036313332006936) (lf 5972893705) (lf 5972893705)) (node (lf 450613) (lf 7896026217641687826484) (lf 450613) (lf 450613)) (node (lf 69825498701915) (lf 972852293282758664) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 7969876249829001691198) (lf 3211591) (lf 3211591))) (node (node (lf 2214830105) (lf 8412526031313100505116) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 9150666023434607001652) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 7969714097152671875092) (lf 62129454243941) (lf 62129454243941)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 810731499300257799) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 8412724189696705167388) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 9150566945342316298294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164155175485482) (lf 7969903248337021779988) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 918820095555379332) (lf 1035930175722176523) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 8486457129393218813992) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 9150566961834990714964) (lf 14966972619) (lf 14966972619)) (node (lf 17249018073) (lf 765696606027989018) (lf 17249018073) (lf 17249018073))) (node (node (lf 117110136316053) (lf 9371648634557661675544) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 15101272279) (lf 1080989262411546724) (lf 15101272279) (lf 15101272279)) (node (lf 3490077) (lf 972868785957175334) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 8265105198911463276568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8486421107193269551156) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 8781325796003048243212) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 999906875724660804) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 963856091224653852) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 6862963506918730334248) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277897) (lf 9150503897146556252218) (lf 13356277897) (lf 13356277897)) (node (lf 69826438324303) (lf 7969714098252183502870) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 981902375571374166) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 9150566937645734903848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 1144030862041235540) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061708313116862) (lf 7305703374689027883040) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 84023517438318590189256710) (lf 7527046284777389129752) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 963864885371519020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 5903624711100845686792) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 972870983906623530) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 9150611964845915668504) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 8486466143189543338036) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691488) (lf 792710505600253964) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3375457) (lf 111057654382666) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1237127) (lf 819749699241558060) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8486313014205142695976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 1116994970223198266) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1974385) (lf 8191147084731138834454) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 123154362876000) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511147) (lf 9371981909726180720680) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232775720983) (lf 1080981565830152278) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7969885240535582031904) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 8412526029114077249560) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148048020) (lf 1035922479409578028) (lf 12148048020) (lf 12148048020)) (node (lf 14832853205) (lf 7969741112153366380552) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 909823888732012592) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 8855193845887406506012) (lf 2214846487) (lf 2214846487)) (node (lf 516145) (lf 8486529193584326639668) (lf 516145) (lf 516145)) (node (lf 1892455) (lf 7010438369321756573716) (lf 1892455) (lf 1892455)) (lf 3244399))) (node (node (node (lf 352267) (lf 98963160465419) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 9371765736944066543656) (lf 3288670247) (lf 3288670247)) (node (lf 112713499443340) (lf 8486529206778466173004) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 909809595080851478) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 1144040757645852683) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 8855247897879028072492) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 855774096133701668) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929289) (lf 9150404799263056248856) (lf 88520954929289) (lf 88520954929289)) (node (lf 450585) (lf 8486322028001467220020) (lf 450585) (lf 450585)) (node (lf 69825364451415) (lf 6051198665889813790732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 7969885257028256448574) (lf 3342663) (lf 3342663))) (node (node (lf 6509830161) (lf 6863008536317934354460) (lf 6509830161) (lf 6509830161)) (node (lf 11953940561512599404548) (lf 837769593363054646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243881) (lf 765693307493105684) (lf 62129454243881) (lf 62129454243881)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p31776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420a8a0c6cd0d5144fe02f817f029944f61db82ee8877018c21d473585021cd2875c5590b311d9e3dd87668e6b034487547158e2a1cd283bc1e50ec70da484047318612079c1cd9077079e1cc43fa87628f0b1da43c2502580864092386c8010e1944ee0758159027944e6014841ea26f051c07b513584360932899c31106851cee1f790b08df31cec16046ed8636197205bc6f9016d0236376808ca2630f1c4ff4705894a031237bc0e301891bce02a80b700aa1bcc37b88010fea1b843828067226204f2526c66b095d28fe51f83c5149944c613a836304d544be03f90baa25b1dd437050a5a14a06c2895c05501021b7485451298a6e16d2893c3ef21ed1d963b280b6a24b0c0c83b51238eee1e0e4018782a2430c3c062511f80aa02dc37988010dc201ac00290eca23b0cdc062511b8d5a161a84dc0b7213604fa88ccadb15c218f4574511788da12ba88ac06106220312889c59f0959444602480a4a21f167c259510d86d64202885c0e50189442605e8342a20f00c404650f381a2124487950a989120154854510580aa109a881c0b70de620043c384aea203009406250ff86360b3a034c055000e01a237ec6fd016d43f635683cea1f7012c04e50f980aa057c09f50f78c36115a87ac5a51ffd43ce14d86d780aa1b5a878c6f3016d01be02a806ea1df02dc37988010dc201aa876d07904b143ae0b290808fd720143f5868094d30f1453450e98f0e12b2838d07100dd439e02a8068a13f015401a8068a1331694259508180aa42643dd873504ae00440029080a13301543748709213d1d9684c825c8deb1f8c3b246d3802e02dc37a86d28e7f1eec39f50e5862a1972871c05f09de053a3bfc7690efd1c563dd87148ddb1bb405b4fff816e12cc7ff86f2a1c30c5433950df880a3fd286ec21b04950af61cd82bca1b712e42ba8544a0d7018483550d980fe0af286bc3110675435618782cea1a7202c3acc8050eb11bc63c887690de11bbe39f87bb0ddd42e606f82eb21711b6e36d8790a1a3087c18b82cea19f433c07e81011429433e4cb810312354336188826a8dbf1b7c3cc506b862241aa865c80b0f5720143d547fb8ffa1fea37dc6fb016d43263d187c710211e564028794a18f0d1c1cf50c58712317a861c5790d65424e1a583cd073d202606e9092900f202440386b280f303840bf8078a12b036c84a50c1857e1cee05b86f50e751ce64008738a17f08642f4825ea17b1fd439846e58fea1b9285dc057016e426c0a2475790121d5a3a2c73b0e8a0caa839d073065542e6024809ca16f200c39d50b599ee0e245e55099a1321cc2855c05921551bb637988010dd942ce02580a0a12b00fc04e472d8c722d8236ec77f0db702dc36e86fc8da31cb439a86d10db61b843be90948ef31bdc05b46d7816e1bcc37b86d10dae1b843bc9095a12a01aa858c0b7084e1bdc857c7f50ef142b639a87bb0ef942ae10c8258a1530fbc21350a787de139421650a5804e0b3a851c165211d428602b80d1052e059405b86f30dee1b4436b86e10e0a427e033800302791d164018744a12f425c05b509d8fea1c1284dc70521331fd437b50978df2405c09e47498db61d2284ac007084d2bee31e8afaa1270744837470190021c02848c0570066033c0af908f80ce41c605b90710dc11c4e3f1871296bf2d9c31d8b5ea0fb41f4396508d83ca04f2845c8010e59422602e80788e1f200c387508785ee0874167477590021dd2842c0b70e1e1bd640186f4a10703c40a647078e0e1f8c3995081827a019c83fc70120fb200437046ff90061bfa83dc6db0e6941e639a80b70db61bea83bc21904ad41d607a81b0a0e702dc3a1907190021bca837c047013941b6030831d20d7086c135506980c20c7410d826ca0cf02ec1ec4fe78d623f9c34e5065881615ac26846df8dbe1ffa831c1f90b5541861cf867f0a89417e0cd81bc8e9f20143a750518772414282ec3d920b7030c2cd505987122be282bc5ab096a1f0c3cb84c4a0ab01241265053876a414608b835ca09f1474826c56d0232134a825c11f06b9412625b84c48fdb1fb434050478e3a1e5e3fe87968f531ea44048718a08b1ec43e3875ea0871e4c820c8090f5140fe3d488090fed40f6072833aa077151434087ad0ffa1fb281cc7930f3b20243ce47518ffa1d4281bc509027613a281ac319058d40ce18b82c8a0631fec3fe87c2a05f08741d6502d87560eb410e902b86320b22814c21d05c60b1a813c4f701ed409602e80e3054a01e27fcc3f51ff1408e24e83f508cd40860bc80f1024d407e36486a0a03b0cac39688010e85406e1d983aca0331dec80bc7e30e0d40561d8835aa0270304016501180c61a14343843aa01f03840bf820aa01b19cc33d83152017129c06247b590021ed2804c0f10251401e2b38484a00b02e410750038a6a1a82800c7751fff20043c34ffd821608c40164ffb862a196a7fcc49d08bd3fde11f85dc9feb092411a802c9fe715bc1dd86a89fe315bc3544fef843e0b1a3e5c8050f953fb62b386a89fd711442a44fe98be23f7a7f3c7f71fcb20244034ccb9fca329c2818cca9fcb141c2868c98949329243138ae1047e2fc2524cfe315fe08fc5244fe3847609145314fe186960f041ce4fdf843e0c5c1394fdd8aea12e42a14fdb87020e44539850714dd3f661c0839114f5) (ReplayFast.packedGroup 6 0x231c07f84b50382411c262451b8a96210c28d91bc8a570efc861451b8a96210c42a88fb0a3607e4905451b8e421f2427f885511f646ec8e288fe837f152c421885511f646ec47f807d00f6225427f852b0a3614cc46e88c7106615e40fc9063037e227e38d87c0912b47242b588a48a9723a446e856910aa23ec36488f511a246ec47f807d01021a1c4638689097215fc35488950a96411444f48e991ea23448dd88ff00fa02048ef87ad0f2e483445984b7238e484447451d38d8e474a908c85511f61a1c4638501241f175c1fb84c2a41b48342b691c9a3a24722906c8f511a213fc42a88fb237623fc03e8081241a237429c85210a5620cc46388b3096a15fc2a487ad0f4213a409d8689112948368dd88ff09fe215447d807d010215dc8ef87ab0f8216ac0fe920b8a7620ca8e2c5ab0a4a15e446348f5a38a23d247bc31907b523d62b188f511ee215447d92098d8e1aa2903c55f09a548162bc90c324070f842d5485590aa4722900c40b09ad47fe0d383aca3fb15fc2a551fb813612128fcc24506c147de11f835ea3eb104426c485590aa22928f9c6cb0d51219e36585be90ab103447a886707222152433c5dd0476219a8f8c52909a147be1da81a7075547b61e283a0a3d7158c8f351e980ee11328f3c1a70aad479620885d6a3c71a9433951e181e606b28efc5770a8d219e3138866a3bb103424251db8ee61e228ecc50d09860fdc24248f78c4223da88ec32f2239470e1d986a88c9f193c0624207840e031244fc3b523860f0444f51d7820607028eac23f06b5474e47b862111e9474620884d0a39f14a42da48a5914a189447a51cd8746472e3ab8718a39323a48e3c62311e947161dd88670c4e23d28e1c07d00fe0ed41d0889ea3830d1c1d151bf843a0b228dec07d00f646e28ddc68311f61a3c1c08894a37307ec0df4549896e15228dbc319074e0f728dac0590efa42bc83d8779001a09628d9c081092a1f1a8d8c0dd018946be00d824a8db317ac3e686d8a35b0e6c1e751ab88c6119c1f99006a35307bc0f68e569cbf3d2c0f58e5ea34f0fbc8d2c4271ae344b40354d659ae235941868d6aa347015c27287ed203205128d0c03501a20a6c0354d7186020bfc6b8519f8ad2076a8cec035084e466e89690e6a33300fc04f519781ea44fa2c9c5930aa9465607a81aaa3270d9c09e45bd8a6e16de2de86a30b6d464680f820ea31f05340aa84ef032d463607981c50355462e34d86108e8b0b4c10b8744a3130c54062518781ca082a8c2c77f0849460e1dc835a8df301fc182839b0df141f683e8258a17f42fc12c5181850a44928bfc6c30ce542b6856825aa2fb128c21d4dd3891e374a8bdc6eb0f2212ca8bcc6710d5145de18a833aa2eb0d94892517380be03128b8c53f03411ca62b586a8833b0e6c0f3819c844f085c15f8729044d44ee2b5913aa2df0d6c098516d8a3241928b5c3eb084945a60788154a2cf09648b2c015084d45862539160a2c70bf42f186690c81402e190900aa15b42b421551618d7a45628afc36921190e761a3839ca2bb169c1004017a02e005a80ec2fd0bc619a480e8258a2b713940a251598642196a8abc36307a945561f8843aa2a7136c2ef843aa2a31a341eb514f8bca45361f58426a29703c40a651498d3614528a3c3210e0944ee205847ca25710342eb474585f61d1415f5127a17a1e2a0e9c1d30139446e35e832107b5441e013835d04a144161b491250e0e423287cc701211943de1cb83d4a1e7019c83f908ca1e31b147f6473d8d8e1a82394c7290e790616070818500824222876c15700dd42fe8568426a14f1b9403546f380c21bca046c07b0119426602c90ec8ecb01643b25091810243ca7fec49122551b4602d86d0900b077c848480382363ff2398c0590e610af603f82bc9003123484c47fd810243da3fac081224d1fce24d911a8fe3016c85f47ed8926429a3f4c1df22751f9e0ef90f88fcb122c88247e380f6441a035c05500d5019e02a806680db0154036419d80fa067212bc05904ad0afe03f82be833f01f40cf41a180fa0682214c05b0851109e02d8426811701ec045445581021152212c05b084910b602d842c8857016c215425b80b2096a12fc05904bd096602c825884bb016412e414580ae051209fc057027d050602b81408287015c0a1413d80ae04f2229c08108a50b0603f82c088af020422b47dd8ffa1fb23d0c7fd0f411c6e402871a8dab1fd436a47d18fea1f42394c7f50e511f1e40090f08d9f2004367478190021f723b7c8010f011db63b7876c8ec31dbc3b047218ede1c823e2c7c70f891ec63e387b08f471f1c3d147998f8e1e6238fc7c70e3d1f663f487d88f9b1fa43e647698ed21f9a3eac7690fa91ef63b487bc8f4f1da43d347918ed21e423ddc7bb0fc91f4e3dd87d28e571eec39547b78fc61eda3d2c7e30f491d563f187548e4b1f8c392477390061dca393c8030e4d1a063f986808fdf1fc434046d98fde1a0200bc6d9002d1b5636a80168d9f1b3c00b512580b24492846c0ed00ae42328a2c0db007e4222866c061219901e602e8078a0970ec48254fe980c23fa2135c06104d509ce030827284df0184137426d80c209b2138c06104e1053602f814c82a7017c0a9415580be05520a8c05f02a1053e02f814e9fbf01847ef5143881a11f2841c05f02f2)) (q (ReplayFast.packedGroup 6 0x5ec09452a587da11ac2295033843e40ca951c30906ca1d92067c173019e019a950c03d0ba20ffa94fc3d90d1e0f522ccc49f0aa61662949c3b725254a76072820b04220cec1a18569077647ca32ac21b04e5194e32980c30ca94a6e17f929981b219bc7ff4ca99a8a05946f148ad8a0a14242858ca891574a64456850711554a66286850311814a162f49284a52b071c04f5259896e130a13bc21504ed49562a981aca0530e9481451a5a1b21cfc914519d86c623a2855c1bb036a36a27f8c05f00c613f406092070d1a16627f0c6c30d513ee6296820a9f6f0bb419d46dba422232a258c6db09613c9615b8fe08dbf1b7c34e4f11804200641db83bb024d3a5e10c90989c7b0c0c855427784ee4a3a71bc7f90f2a132a6fec77b215e405c3bc800b027d37760fd88469b630c248864da783be35e2368c6d11d2e06e46d846d1837606d46d345ad8e0204f2263c3ef08a505ae78d85251e4a37740b28ddd01723c940ab82111e3613fc2d6806300ba1b440b5852f08924a541fb8dfd096a496426346d181a60304031806100be39047218e3d1c6e166c144848b0bca1b447d58f1104b13eae00a800523493c4618583091c8a1af471d4ddd80be01747888ddd1a993c467928fab027623046ee8f109f5702e47928157042201747d58ddd1aa93eae79286891fe13c963418689017e0f6c78d80c100c2017c292853b0b3620dc41283c724ad236e07c86d383e2063209bc05f00ba236a09ac137026a1b4a791c4b509853c6e031805d08953c661f5919c9e2302e402e815703fa08446aa48fd878e3c422d6c5ad1bba1a0c3448685017e018402f86a10d8e0f6c78c889311fa495a6eec0c10d0e1a0c2cd4d4782d2351a46dc8b111b605b469fc1611a79236e02f88b100ba23166a3815b1a7d22c60b9816f02ca3772383c25f0e0e05122d6d2990a5e1a0c06085250b3613fc34486851e3603042cd805f00ba224c46d88b1118a495425a81f10b593c6606080bf00c601842ef865b1f563c8c78c85e11e493eae7d58fb70bc63ee27d5c5e50bd23f5a78dc06300c23f347d585e51e354a6629d929891fb0f1c47e52998d1220944168683106e13fc1e392978d664a4640887c50b5140de3b6881291bb0eec46e4ff183fa223a2d6c5ad252240da6fec1fd118137ee1dc8ff090730b7419d48179072205a6a0cdfb1bfa0a6c6a05295904e07f44565293848a0d6a6b5c2851ad54a463ce87bea07312d49489039206d4a4608088b2845308543bb877d0e4e41ec3e9822904b60dec30740698dce1dec0348424a51f0bf484c476382ca1d8a946c6d104b14a2e16782c925130ecc1d55287842a4a161858258a14f429c3c55283923a0e24486528187e6117a93fc3b51fe149f62a081a0a1fb07bc18690fca4f707940768144a4f303740e3809ca4ef07ac075815b232549d62a98ff8a4e70c0c12f527183d605122c9c56108b6164a937c38f070e2992936c20724cd49ae0cc839e90e321c493589170202284a935c0fd0206264a438c95f13ee03fc5d74817902e209c0818820907321c441c8101107921c607f80fd10e125e64bc85f912ed40ee1a5819b207549a62979064a4cf15a42dd526582260d82931c02d09a60444930c10d0415150e2bb8542a4bf0eec04d82f2a4bb101420a802ca273006c89c404b8096029283ed07d00d5496e03b82b0a4b31e4c3ce84e89c9f39c41b28e4ea48f03fc92352579cda0da47885255827639040b98d4c802f005c3f447ef8fde1e64261525380ee064a928c56f0901493e29884d2a49b18d4358524b8aca145c2695249892a19143dd86fa9dff373416b8efea48f12d428284c4a47700c403351a78922469a6d2d23b1b49491670581b91b9148ee91d8df1037236ba754c69b1d5136966d28e94a487163c2dc52418aee151291fcea71da206dc6e4523d8dbe13126f3c7dd101936966f381bb1b4948ee0da81b71b0d48e60dc8db2a46f0c5c10f826ca46b41fc09e523381ca435e14f90d6a4630c4410d829f04d948be7ee85070aea48b63d5922b8f8216aa914c07f05f61bea891c49107de10b48918456a44f16c42cd52258bd210aa752cecb036e3a92911c46108ce48862b08556a43f020424987c6a43b0c240f787789f4309ec10a82249dbb16842c24dc788d611d46e34edb9db616842d38edc9db73e842d28edaa42f0e9c0d54f0b861e0b7410e82c69ad3485c6b482851e15486e07092198086422290bc29904fe0a5c6b05215900e1fda908c05f2421484e237846b1b11466e8cd842482cf36440b38d78a197432c2a2521180c613f2906c0dd1b1d35c62458d710855374e6e98dd7092a37423a2c61b0e89374e2448dd2a417013409651d38be209ca8e4c0d30912426a8e3c61b0c85471618c80c4a37b03ac0768d7aa137015c84d51bb812a0bca831c2fb042e0b4c15f48ff8932178421348fb81ea055247ac3b906b923a61d3831907a90d161d39034867b0d1405d833c91bb15bc04d81da91a314e480f48c786ce3922459c4b50a021312421c4b5108522962bc8895a18616ac42ac7c51021210e28090c3098a1e5c4064833878e1aca2a5c6070d3914862b286a88a371594268413181e606aa095c131003604aa0dfc1bf1166215447d851b23a6215435088fa8a37152c421885511f601f403d84ff0a36237429c85211066) (ReplayFast.packedGroup 6 0x116c22e8ed9239a00b465393051a82329e19b848500a20bda627d2fd189b0e246874a238746158475986a905c64c52332c2b31c46199462691c10ebe1c7c3108a23194e345408183c5037a0f947004c4d8c42313a332cca5144234446268d0d02060f1470086651c1d4c5620685da9d67158475952fd8c46421e1c48d049d673acc9828d409d6719ec16f86a89a8334043148d0c881f103c01643a383820e8c6a04df9871232c2693c38919790dee3108d2506f60dd46164a038c42349a438c18d104121063108d248db713fc28685010db50e8e2b0848510820e8c20692fd26221a943638df9041e3c2c19a92f110e2188c1c28a9c90e328546568aa1197a07ec11186071d650e8e420845b0ac2121420683a28ce319c433b88459e161762338c6a50ce20c6c843475189961d421d1d313261a4c448ca83f70332083c991884510e21b34346931514064c0c1d14a03a6064ba2438c69f0d0e1a240c88871219e280c1bb83870a0225c2422c3f70d4a1b1c6fc8335264a188c4228df5260649bc48b532587ee21146fa930324de246a438c62310e2280c287850113414c8e97192df26221a948908df985ee0874167831b0ced37d60c884430319211627f850d0a1e06444df8623138d21062b0848508ba06a416293230ac2121420688408997040c26590470379210616281a90ac212141fb819908ba103c986802d0172083c96f884102064c0c0fd8df90b4237d2420c8410c462112991c40d081e00b445a93218c4622ba98fc05f00ba063c40b8a02a607040c9814d41a3ae4c446a0531d83f63bca2d7c1030b5d4c6e4fe9319870227b244fc31b0ce916be0fd85af113e06f26f7cdef07be37c298bc3a30c5228a298ac50d0a0233543118ce0a627006c0d5531181760b3c01381aa9a8307042b08485081a3502987cc0f0c4232f41bd8c0ca61b03cc097530997e64c1e1c08b80a5ff2e0c1c08bf69a8307042b0848523ae1aa416f82e31a8219ec97e498f8a0e263a6a0c20f25fe19ec6a083a325d135061fb91950332040c98481ab004e03cc1678317260e3502985c18d0a793506501850d0a1e14046a084fd19c618a466a4d41887e0aac0c78935137e088c6a0530983320fdc08186a1260f13fc981c4cb0f361c84980c1fb03794bfe33d92e2a3af15848e14c4b881e12121d1c6210c4628aa0e0c1990ac2116c22e82b301060b9423c8099012a0e8c98191cd0bb64bec98081c125fe475c38c86230eae470462553058c42340e3118d02a607237c31185dd11b14c06650862319494bfe3118a1e838328840e08c4ca5f72f4c3118bd6a39b0b0c0624ed991b2188c46f43a385ca020c1d18ed90bba4732607cc0f06f633028e6c19905664bc497d86231426473462052fda5ee4bd297dcc45142a47361a391cd23714be618c92170042031297bc6210c4632ba97accbb25e718a465652f1975e188c5d94ed983520b1401688b50c46177445743a385ca17741d14a039bee38842d28e289403280c1bd8a388ea328041bd8a368d6b259c1c0895287470b84041819905661ad476c8027004206a407a80f3059e471418d8317041e13041d187510c42188c33b8a2a8ea328a4314867714690e8e08191d70e3a1c643a887970eae1314265867f06ae0e8c2e9837506ee2ff2974ca290c5228d2972c389146d07060818347239a070276cced903553e7e1c48edb9a6218a46904ed98586031402e80630891388e18d8658898313fc71185a10b4e3b6c2608df89c47388c7cf85a31db11ad617086b525d24b9433b86cd0d0e1a7c342843b08894bbe5c791ed17e94bb65f2862317e52f0e286850117854bae1c0886ca5d319e497152e187022e1a35ac2e706361aa497286590cba1b1c97086b4a5cf0e4453052e18bda1a44349853d089201dc970862317e629841c18b80a5cb1b0c9714e238982388c2d18df4a5c74b8c5f0862117c54b8e314862317e14b865be8a5d07062f9235ac31b0d6a19742f68444a5bf21dc311887c8df3079c37c5077850a41da883c0f1220d041e01d8106a5bb034c95552db8942488a034c0d300d11d8e1428762a43b016490e4edd891a3b726b8c0d31ae1468e0f691a2a35b0c148d6501d8506407239ac2fd0e693ff60698ffca5b30394108527d83d249f2937c39324dd3e860198fa0a44b126491252438626442a8fec6c52485464e0f59192a35312e48fe4e5fa352397a96bc6cb0cf50af618282bc9003035c40047f589221fd23f9c1ef0fe51fc618387f08fdb016c3f651f18aca47c296ac55f23cd437615090dca54b12249524ff1a4963fc2969c56f23f5474e18f91d28fd3015c3f447e381921f8a801c6c9200540a618c90289fdf0c5c7f752d188c24b3e1f984d6a59b030c23052cb8bd24a32964c53b0d414b1e28c84d0a58b149c27e52c387620ea2960c31104e1041e2608106a57f009c00d824e9f6f0c4406f8fb683a703740e952bd843609ba7d5cfab04b5224e1b48892a577034494650dd8086437295cc3b1075541ae14f906aa56f054c8b48196a51b3eac9465273843249ca95ac04d025d49161c9838912a948e69228ea6a15742ac91c8e989a7b1594269417182e234f2959c0e50b6d4ac615280e306854abe1d682dd20594ab60818842990f32dc1fd8c86a557169c25952a9842a0c2412b519981b64662953c04101e2))) (q (q (ReplayFast.packedGroup 6 0x2f8a3d4c40f0382408c71180bd094238b43d4840d220128060cc92888f531b2410786a30d06113c772848501062804971930525ee280c3108623145633bc08187a894034b8c97a8845146a280499689cf0f661c8498b810303f6070a51aca351a1a33d475987a983f6273c3d481c29dcb1b2422783f71dca4b8c98292f7140618843118a2b19de040c97c4ee5a5c64c7465d8ca5197e327450a857703f63bcc77286671de14c766a083f7108a4c74992932d8c5233b2992c9cf096e1eb43cb84c902064c5a98eccf51d664be64e784b720861322716ce23094202f40e08683081e0ecc81186a90ace11dc7169101a20249b611d85dc9c5b38b42228449031204aa880c4490bba010c5e150878c761aba711c1c11c461a8c23383f3090a025423382c32201388e0e084670052007c09783f30d06103c71183b320461aa42b385d71c5b111429d8685210e4b8c9828e2d1405421e9718689070e0ddc4bd4e2d8c464bdc3108cef1a3228ac2bb863d020638b281fd2890d120f6a759ca35020632ea700c38506ee29ea699c38506ee29fa4eec38513b92f0e9928444943718e431e8d06881f070470084a1081e27d6351867293e70e1456a49cf896e150a330c4b70a86143481f869c88b315dc31e931c881f128422c80bd01820ecc7f0840f0a971b2c339440f8cee0b8424283b324120b0c811844f081e152c4e7840d07ee188c6fc908713e64a241df83db0d2a198429c49f3833203d44f984ff0a02143427e8cd493e74c0c50d84b7265a15224e7c3350766482497e454b841e0b84242833507664824161840d07ee4bc4997854b07b61a5497c454b87ee4bc499792890332273c4fa8bc30a95273e34a8eb324d9152e69989f313fa27dc4e7854b0a914cbe5e58bd717e62fd425b850d0a864cb682184c2881f0b8424282c5081d4cae52d839117b54ca61c48cf6a5f334cc97c4e018382119c012911d1c01302e1bb8c0aa64b112429d90889c03070499282e51c014c9e1bb8c0ca64b0ecc0e08467004a0b0c17b809501894c8e31e8ef293eb34cc4fa531197962f5c5f9922f17814c3e06c9102a5fb0e141c48ae2a5f70e4452e52f993fa4b9e1c889ce8a9740fc2a5526d93fa273c1c189eca3af41043df4e0188ce0fcc7004eb39a66188c34a8bc917ce2f4c5be857703f60f1c7694d338c462f245e98be51a662ef2700c4850d4619ea699c1fb245d34461c88a5a98bb0e24678437b8d9616ea103c62317a5070622e845b0ac207046888557034a081c1bd4a39863249b2103ceb301360eec103821d1c0228e21bdd1d708ba158404d8d110aae069469983bb06f60bdc10e8a39048e08e462e86230c420e145694c5d98ba18a41c28ad098bb0e14570469f98ba18a4629437ba3ae116c2b0809b1a22155c0d290d11a660eec34f848525ce450435486b70d1e1a3447d840d0c460dea979c62318ad4b9e2068f9e840f0bdc18782cf040e007446e85bd0259475e699856123ad4ade9738bf28d3f0eec3548eb3061e448416780e501c6007446e812d0d3e1a24910c68723cf4adc0ca51d78136121420692e29d67008c05f82ce9c1f0ddc44d4d33a442117422d8d1101360eec0d28d33059e28e418782f71c03014496946bf8d861afa699c023043a447417b4d118ac2479a0e0c5610382155a3ebc7d70c3f171431e861e988f0f146234a038c46280a669c3c518ad318610e85da912b15e428083c503f6225261cc38918ad303e1e2839c94730b3c05f802c944714d42da4a018c523402470c21d0bb1237e1c488418c46210244fc6230c42334a438c38906ee30ba3adc3890ea30ddc61b4661871228b49568cd48c2b28dc9568ce089970e2469a43a3901e1ac209bc12f005a017409b887085cf0e045be42e3881a11220e0c45b03820b8c36586c50d92388c173919526224c4c97c930d0746132c310819908b6388c8ca931125f24c4c98684cb0cc218541c48cc08c2b0acc1c48c6114720d1c8e083c502061d6c70786150c7a1f746968377096a1a4c3488c188cc30e2469b44cba1a2227c2658d27071228dc62f8103078a383c3308e0c89970e2469843a3a5c60e8c3108bf70bb20e447f143a38bb22fcc11d92e685cf0b9c16281a908b60b8c36586c90ac2117426583a28ce30e246924539871234a2265c4cb0c420e2448244cb87122402173c2e30d960b140d4856108b6117417383a3a39a00b404a8c4a85cf21f4310888085c719c48eb8561232a434422d83a326224be435482e705c61d441ba86210332237c2ed83f70b6a16ec29c84ff03e228042658c0e91bf1884311837718591d462b0919521a2116c1d1931125f20dd40cc88df0bb60fdc2da85bb0a7213fc0f88751261d237e46f92e925e616d42dd848509fe07c41fb84ca91bf0ddc61a489f86ee0dd461c48459a4618a469947d78fba1f5a338c56108b6475c1d192e30d520b8c2ec46658c761ac229cc5b50b7614e410543a3a62206ac0138021059e448444f41c18332116c0e083a31446237c8ca93112626434497c930d11c219c4332838906ee0dd461346658d821b1c42286648ce323845eb8671194f18845ec48e1a5f6238431193050d8e421a470cd010c5234343638c4c91bf11746538d1111be21d4700862111c13806363838911c5344616281a90ac200b420d8484994f0b140d486a50ac2) (ReplayFast.packedGroup 6 0x187e20592d2844715ac2ab822326260e760e080f32401088e22d845d034e06a40de8019038315ac20581c083af23242bc89028383419426b8531024d06f60d482c50ad6473401680950832121208ac1c1204606f42b783bb0136045411189cd036207640eb81f1141608140c3817909fa187c1ce88e125ed0e76159844f176631146528c9d192e3f7491787b3197a1d84341839d078a32fa30fd023013615bc1dd89cd036207640eb8a0b02f2061c27e82050c3e2804332809b0ade0eec4e681b103b203e44708a030c42188c982889f18aa0f144214a0ba41604b417b801d21a927360138029059e211606184668ccb0e2433288e1139a3b6a332c2b30cca2384811844f108a3502332cc4919ea33dc67c83c5073a1d8440986650d0a33ca500c3890d062804470884094031a0c4708eda939b15bc3648a228c3f2384971422383820454111861f0712238497c93251979187e47092f0868f0e4452a4223838206f408a8223071223841a3440f870a2baa1a3c44f0776026c2078347253e187c311902325f234149778d288c3f238497c91c084470eec04d840f068e4a7c227861f044627343d7862311c22f4a4e6c62311c22f9a111c8e10445187e1dd809b081e0d1c31188e125f22f92207c56f23560dec0618205059e007401381b1025a07621a3c34707124a7c20782b3089e187c97c8c5f1a1e0f144e790450739187e97c8d34881f4be467b4347a53e026c1dd856f089e4be434f8bf3235632bc06190a4822b06f40e0861f218a0e24207811525ee282c7788cc0822b103c30f82c5143a0d1c5158a0b022a18841c389ca937b0e1c4e64347881e0eec2b79023089e4bd41a384b7140618848ec89c51a06188c2bb89cf0f5a1ec43d5879710221f048d4883309fe143c2808c2d137a280444f52f58d0621028ecc6231a491d461c08c2a881f103c1c4861e881f1d4430f82c5143a282c51591fb022b081446e81150212103c0164a2b87760b1404d8a2a941715bc1dd82c5013628744e28a0a943b009450e47518c3e1d448ec92f5077615bc811844f108a35044e28edaa62f08148fdc387138d271636486a8908b12dc4228577139e1eb43d887ab0f2e20443e091a90a1e140441989c50c5226ec66892e9185527164e28cdf25d230d28eccced0c5233d23a8c6830d1e1d42862c1c1037a187c16283bb0ade2aec7f090c523b20e241dd856f241247ec98b93258c4632c298bc5490c460eec2b792092046113c977854b1a094bbe25b8577139e1eb43d887ab0f2e20443e08833185e46a42878501137e3354974c149258947ee3118d28a3b30b1455d8389077615bc90491c18c4633c2862c1c1037a15bc1dd8fe12412187c8628d270a92408c2a58543871212dc1dd856f2412113c6878d350aee150c3d687b10f561e5c40887c1106630dc86791a98b5613140f880f911b9433e27f850f0a02271c5008ce0a18b15bc1dd92092652187a505ca0b25a533be1e386b0995f1d340eb4c5d87022dd2607c38116f12aee2b783bb0d52026c3658a2ba5a6101c5058a1d8182119a34fc69f1765187e3ec861e8ebb15bc3ae4a0b8ade101c20d8467005a02f40d181d903ae042410847d9881a4b4a3aec7f90f2a476230fc09b077615bc22792f104461d74311861f25c62f9c9048be50f5e2f4c1bd82050faf0e4c4af47af896e15bc4e787ad0f2e47623aec61f25c60eec2b7844f24122fcc34f837b0e9b08141c989628d3f15bc99783f723f5187e97183bb0ade3f822a4c4a108ce103e1f992d284472f2c3118bc8837b070420782b3089e1ebc0de82230a9223843118621195e28ac3a68c548a9323841a3c6230c4233ba111c1c1081e1ebc0de8223068e23849744347837a0acc22788e10d3e066c8e0875f0f62152497a42238382103c3d781bd19ea18a44708cec837b3e7c86890230566113c470929f037a188c1118347188232cc509819b23821d743ec861f0bea32aa1a3c8e1253e06f422782b30c46088c7cf90d1204612dc50e8a2f14160d1c3eb85f5144d1f5e2e287d6943b113c15986230e9a4be461c4223a5f231720ded29f11c20acc2278223143a311465f8a15033647043af871f0f6246a48ef8c97194a159c365837b0b6a07c429190cf03792876470929f04460acc97c92e5089e43143a6c19b0a9241148e04223a1a20acc6248a1d193a33b467c8103068e088c3a68757181d088e1ab822104462aec19a82a8a53f3e7c35f8319253d3e7e250831b1f3d1ebe0e0840f0f5e238647082cf0186119c3eec3f30bad1ebe159844f25e21f74977862317162f244fb8be7033615243d787b30fb21d8430f909317be1a4c5be52ef971e2f2c4fd931703361ecc3b092eea62f2e3c5e5931713f51f7634593250c462e2c5e489f717be066c25b85c50a921eb43ee834b0d1e2df2992cb8f17c22f2c4fd8be9033612dc2e085490f5a1f741a5931d8d1e2e0298bc19b0a914be636392f9061e19ea97cc6c7059e00ac880c467208712843394f9f859e00ac2334ef18c4232f2207d12b081d28060a484fc8fb70efc94543a38c7a187c3ed87d9077e0e8a3edc61f0fb61ec450085489dcb08ec2ec4eb38c7617f47f34e2d878e2e02711c67f098934367ee9043116528d61c08b7a8f530f4c3a8440f8f52103c68648df8c42237c51a4d0da5c6237c7cf4a358c46)) (q (ReplayFast.packedGroup 6 0x2f02625c3390662031257dcafb16052be63118af8812302446254af98c4e2be2977c623175d4b9e1bb8c2aa59f0ddc5844cbf997e3202926c7dd208611828ffc3b523fd47062d791c10c2a49343ee84610942406c1c48c8aa49b16bc64091c18b5e470492687dd08c2128480d8389257f18943138b2aa55b17642fa8677253f1a4c835524d8b5e32fa664c5030a1a33228e0c5af21ab189c3128aeea0371b1c3394d27a49a19ca640cc810c6218bc5934c8196ae18cc6404c8b96d218cc6454cf78d8e410a65fc6250c46189c591461595fa18cc5d045af876618542d7901b241131ae2eb824e98bb317465f8bb498bb0e2462e45af8b5e349c67b85af18d5327698d8389193916be2d7861507661b0c8e1901b8aa20eb276cc377184d32be2fc869c972f0e2493045af9db216ba4eecd03113f0e2490545af8b5e0ecc30a90d5239a4cac1c48cae8b5f0ecc67b91eb0c2a43548e6889f0b5e27744fd45af9bae2e5c5f98c8b06ee30dc867901b03324c0c23985ae972f0e248f591c0913f18548f590d5172e0ecc8e6929f113e27f294fc3b3239a0e249734b978c2a33dc5cb51cd866a08ec1774b97972e47343128c9106ee30241d983a9077e4ab434a8c70972f0e24312850d07662e9c1c08b7307520efc94f881121862e5a94fc1fb0f8a16ac2bc8b978d2a2e5a930d1a91a4148be1c48f9ea41718943118c82a40318945d34c6d8c6a19ca3d4c3810c462df230accf70c2a1b0c34191c30aa24a2463692010f522fca900c68f18da47761c4930698db1a3c63691cd0c4a47661bb8c08a39b18945d24c6d87121a3c3edc62507022dca3adc02918c918563ad8cf70fb618546368d279a4e2eca636c7db18d72e541c4862518d52e563128b948fb71b1c33d82dd0bb118563ad8ed9058a0b0c67b91eb18da47348ec91dd238615446878d350fb618541bb8695186d477648086a3141e31928ecccf70eb631b41c491cda3d62fcc8e0c3b3072229848dcc23b066a0ac46a0d19905ed31b63ad8cf718da46e43128d41066a0e248ddc385152d46e616286a3141e42962ec85d7048e0fcc809846098db189467b8ba518da0cd47eec39114a53b66365855d238531b63ad8cf718da350663b8c858fba118263bc4a10cf131b616286a3141e18944378c65a4ba175a507c1a90aad1d6e67b8a0f0d1e1a0c76c8c650c461d6a632d0a51db128465ce862517c1283e5078fdd19ee284434391b89423283c7ee8cf70d0e4292507ccf7141e2844311862f18cd284663286251959283e7ee8cf723d60ecc86a92090aba283c27f873c941f283c3118c6d0c5e2842636c6230c5e31b2637c3350cf531b66378c7918da3232507ca0f19a2348c6808a2918db12d40fd85791a8248aa507ca0f0206189463b8c6d190a07ec82bc57920ad43567ee8cf721aa46e63118389235318bc64550d59fba33dc852d0a511914316682850119a942961c4862519053f7667b8fdca0630fec7914e2d9c5a2fd27eecd031f3f2f84778c62f17413b6668193089baf0fd424e84609a831e5426284c30206283c51483fb1421283e3118625141d340e3128623173933e62228045089533de1d9811523fe04da103c4a10cb904de08a83b3026e081c35183a9143a19cc250832118a932fe1bb8c10995f0e145654c9d86ee2812627c377183d081e08a83b3040e0eb2532ca6506fa2e12103c207026e06b401484670942477423c86772172177223dc3b30751081e08a81370766081c23d88e185e60bd419a92bf0f6706b41d64207822a04dc10386cb06f616d480d88e10a6e082a103c3b3022a0eb41d99209022a04dc0cc87b3035a00a423383a901863f841df83db0d2a00a423384a1022a113c1038c4f089e045401484670942081c013867706460cd412782f5010632741c4889f870a2782103c89f040e227c013867706460cd412782f50106327431189f6993b07ec8dc8c9d07cd04de08a81370766117422d83ad03521b6c02e806305c51b6e88e809904660bba09bc11507661584904845b19ee04dc36d8d27264232ba64ec71b0ed51b6e08a856107660eb464e8cf7241232fc00c80bf261a3b641d483db0d2a1b6c802805f00ba4c2c98f4caf876632ba67bc6cb238533ce1908678826f0ecc08a83ad0352117465f80230032017c8028136997f04541d9845b195f0ea488e8c55064219da04cd11d005a02641794c9d876615847f04c55a23a46ec0624a019bae370c3378dda939b411c45949c983f607dc4d746658cca07047cf856b081612141708676838319940e0856b143a10641d982c50136044446f92d28223134426983f3022200b246fc3f3099e00b40d181d883f30e4c4e441c1838215ac20b89cc838307e40e0926911bd07e6162866503f214a450e84190ad6134426985b707e6119c01680bd24c107e60e0916d140219942b583b30d52113c83292690d9a14c40fc928907121ea20fccbd713f6258c0fc9310989300b409392ce988b0e1c4df41c18cca070220cc56b083202642424a2b946e33dc69a8d0f03f61f6c2bb88078b56201c3df41c18ad6102c24282e10132070401484671447128433b4a0b83f6246a501c5ab20621a72500c6650f660e724e6c5db05ca1212470c1ad017a00a4233489f97ae227c4fd48c98712348244fc1fb26211ece00d81ac873b15ac1ce46658446) (ReplayFast.packedGroup 6 0x189c5804223822a157c96a855708b611741e88099141e1ec41d981bd044647341c288588f634b543d8862713d51ec62af841709ae1ec407c84d109fe155c0cc8a0f25aa2fb498081fb0e421f241bb85ab0c4e2c3c2428047024e14745a185790d1e2dba36dc22f0bb106f61d981bd0db50e761ce811487a304541e8839d8abe4b541ce85568f630dec404900687a30e2408a92d507a202623d7c5d90466429220ed30101f2135c968841d07e6404c3d4c2330bb10f4631290d507660f422d7c4ff23a10f461c891b914a50266311809907a24c122a4c37b0b6a14b410580e50cf50f461c4809915f10e76205839d09ae011c24241d38d9602f41bd8fb90b6902660e989dd08b6117408a855f141e19949768623076623b488e809905de08ac4f941d393ba0454332838908b61ea41d983a907a24b7c62a41378abe014402684d6822b04dc08a8bb303a604dc08a8cbd022a04dc1c48bb283a71a2499341158b5e045457a81d3022a04dc344862318150e8e63082c8822b16bc09b83a30a921d6c1c481150c4e2ce23adc7dd08c9152631185488cc30f6c1d44549826e37e41d1c13703a62e5408a862715e1074e97781378b5e074c3618ba703a61a0c0e9868f0746152409b930911924c0c0e983a30d1e47722a4c1d30d861a3c1d185af1902118c63b833525fa4c222a1c4b519890e8e1d181d30d8616bc5d343a383a61a3c1d1813715f2188c96741378d8604dc8e143a38b5e074c361875a83a7150c2d78af50b5e074c2a186c707461524330874d93d218c45144661a4fe1d6a2a4c5af0a861b1c2a445438746074c2a186cb0cc22fcc51b931724cd1986365838913f61d34933454383a60e8c2d7854314721f7423384a10ce6408c51c87dd08ca119c25080c3089e1a9422c8b4b216a12dc33087af1a1e273c2bb87ad0f621e5c40888330d6630dc1df90cf0752130c16483f718c11ebe626844f0f5e11e42eb4661a55a2fcc997866117d20fdc30082e30bba19dc5308077204928e62278a3908b234346888d010c622d42688c9cf0aee1ec44088c6d98da1aba686cb470c6233b251cca39145618c41c48b688cc32fcc3308bd68b9f0cd434f45438b9e16bc2a1875a8b9f16bc0e985cf022a11941f985db04761a7e97e92b68b9f16bc0e983a31472173c2a1c5af089e074c1d18b4b0d3e408c2a193288b9f113c2318465094200ac00f83f31de24ca462691010aee343433b8335049e17342e78f009a1b19848d44b4ba5ca27ea51cc6a325ee132e1c48be083a7074c1d185af1472132c57ac7dd19ee119a265c6c7099649fc4f2c62313c928e60e986c70b5e15268e184cb026f15bc09b44cb8d8e1d6a0e9c54909961b2c2d78af50ace0dec0e984a10a95074e50e84672356007c06e81d324f202741d68a3907552d161c9896895eb132c36585af0eb52aee19a92d68a93132c36585af157604dc2a4867295771b2c3add04308c5132e2d784cb0eb6408c3ee846709424ab455d844f15ea2d145a58bed8c4e2d4a5a5c9cf0aee1ec4408889f0c4e2d8a5a2c62716952bd6227838915ea34344e78577168a1ec45f68811113d34363138af6968b14344e785770f621eac4088b038f82480c3594af58c4e2bd255dcabb07122d1255dc62716051d6e3ad84ca913f18f4357475b8b5e28743ad8115822a04da3adc46500561d6a08ac3b30b5e2aec08a809b04660bd2265c4cb15f20e2499244cb8996227c1c48137022a497c19a862313e5296603b844a8997132c6818a590c462f9252cc5af089e04dc08a809b24be0cd452c87af1a2129661c88a588997132c44f8137022a0e2492f8335081d132e3118be689830e4453343a38b5e0e8c3ee912b08c911662658bf487470e8c2d784c125ea48bc34c844f08b2388c3188103168e2d446868377167e1a54585445999ee11642314e239c464b9a917c38916d240fe3188d20945718c457e44c1836616bc50e813708ca00ac0148c650b5e06cc1d9813708ca00a423180c30f660e8c00f812f035a0fcc01580bd1f3e48bc26086cb18ee0cd481f92fc898315c4107920914561304687522f874606cc09b922ea63f18bc5f051018c5e32325d3c7dd220111662b38ba706f50e8e0d9931f026e16bc811932107461f7423380bd094233dc82192ad0d96083c5a2862716c62d4c22c8b4a968b189c5b743a3a64206cc98f8137074616bc5a2856706f64c945d3c56719ee48242338ba723552d160818623089e4c143138b45169a34343438b3aa64b188c982532187120e8a98fc5af08ca00a4015846309420e8c50e83890ce61b1c632920a840f43841034ba7803e074a57dc5670b690e8e0d985af074604dc0d990230c4e2be45818af50fba119c05e84a120864ab43658afb15ee083c0fd85771de50e8e0d99023089e118c23284a10052189468190d5174e2e6495683b3173e0e8c15987b2a6371f4c3be53138af21aba988c38914094c361c08bf2a6170ce433d51c18c462cda2d7d1c1225616ba870d0e10cf54396872867aa60718c45b452f79a4228a41da920893cb189c4f245af8b5e4bdc981838926164b9c318837716154c2e71186310d122da2711c6891a410d5e7118356a60716bc97b93030c464c2c967c627259d4c2e31186270d122d6a982c62716b54c0e2d792f987124bde57c92f595fa18c45f052f18d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb64ab837712d91b0633d90250891187e05e859a804731e401141cf834e33d2011c82b0f5a008c0e7927f0d82187a415c7ad004620ac3478381112d1eb63d68023039e49fc3608c5523ca49fc360888d117633da446ccf70d1e0e0444447ad8046073c93f86c118aa1eb493f86c119ee2354347838111191eb63d68023039e49fc360882b11c61a3c1c0888e9057008c0e7927f0d8233dc62a47ad876a008c0e7927f0d8231542b78fe10446188431387ad205a0d841c9811712991eb61da856f1fc214340cc87ad0d1a2d023d6c4b70f5a436a0e7c02310560ed4011839d1fc2073c58f482b8d0631520ebc21d202900961bf8a728047075c34c8c55004a008c5cc475ba0a226ca011c1d70d32315401180258ade103450e402383ae1a6462a91e5076a008c68188b511a62e7c4814023a3ca0ed40eb869918aa32346818b1f004600940cc89f325860efc415875b115222f425b850d174e1eb664587ac8eb715dc5cf86b31146202c22887ab23bd075e60583b50eb6075c5eb905323aa26cc1c78ac683af44ac0eb461f98aa240467b41d78eb6075c62a89011a05075e30f91e518160ed41ce86c70d0e075c6818bf517662f0458f8199189231b23add12b0eb6187a636c80b18d91d6e8958b9922561d6a50ec47d143a340a3adc75b0e4215dc605816b21aa340e1da8b1f0bae17640d190de839f073c1ae482b872641444154cf7876a2c7c0d185d70bb2101c7fa4b9f8aee12dc2868c8b0f5a20345cf86b303320efc95c4c8b8f2e322c2624cf5a05a4052646c12104920d82645c0f906b9302e1a98c0a99131eb43cb925898db15e46364c818af2421a63cc1a7076a2c7a307c7d30c1d31de1bb8c2098173154605912b0739075e0eb816a98170ed4904856f0d120ddc60543ad875a23dc1d54c738c6e342a633c49f08c131568958c550c293186326867298ab44ac1c48720989b10dc22547c9843a1f22367c6cf0ee20ffa624c7ab173d302e60586330c4a2c2a605cc050c4e2c1a59bcc0b0c66189459b4c0b98ce189c58d4615a1aa18525f6c4b70a892e9e25b8fea963f40b42ec461f8c3e18943138b1e973f12dc9204b99973218943138b20973331e43198b50972f09042ee4b9587020e445274b67870a24d235ac9610d692d5e24f859a9697017402f819496933f2477685a51fa128e60ea88fb032127ce51c89f2964f017c02e819295eb259c1bf8b8495e3048c1ae4a5394a62f442ba8bc494a715e42bb8bb8947302fc1644a29872625724f9c3b5005a068c42249f193e23e342d38ed293e3168c2d08ece93d33b447c585a51f25277604091c8939f0ed41d5496187120ddc1c3897e91c30e243ebc377070a29f23e4c30f05911d6e3ad86250c4e2cb23adcb6b0c6632321cec39d0c4a189c3108b288383070467a86271691070631081c08447088c313862116d91c8695f8c8a8ccb15b408c853109b1187e5a3863318e516be1c48ed88a930ddc1c3897488c7140482b441d890a4254224441987e611921cec39d0c5618b4593439d991218cc5b342239a6218b45b441c18c5a2d1a08ac1150c5a18a45ab41159a3e18c45b34111838a06b204bc097022207045d08115263d07061ce811108c6128404b81150712406c9304115873a1d6c088c39d012e04542b5841d02222f843188afd076607041118115012e187c57e4111822a0e742b585490766044433282228223152404d8115073a10641d980970fae15ac50e92d302220b1417a822b25f9152620e8097022a0e743eb922e8a573f94295441d822a105e20b85d6873b04542af839d0d964b542a4439d822a157c1ce86c72386107404b924d190110761ce926902290e761ce809711c22fcc5eb8f9f012e045496a89fb0abe155c0cc8a0f249a1b0c5fa8615083a1c843e485af03f60e042d58b810af24bc2470c097022a0e745cb84110abe13446eb87dd08c2128429884490bba409433b47d7943a1b1c2b5927f19ee119c0158029003e0fcc624853309a1025e08a809707471b1c29786a0839b15e466741bd878e430a04cc3110ce9025e04c81bd012e11943ee920a837b04540de861f037a045404b8099264a0ed42b584170746135c24281cd075906f631181bc85cf011c06f809c837b026408a88e10379074e2bf8577199906f608a8097013206f4982409781320e2404b81d30d1e119431187dd05cd074e04c809708c604540e986230712026404b846507e604544b0856d09ae04642eb87d692c302648118389012e118c25080bd041e48043128d03173227c45cd92ad03f615dc9918b9e8f670e4c4b04097822a026404b8027139e0ecc162861f0f65273e1c4912b15f1025e08a80990ad6287404b8419139e026c0888484939f045404c809711c307042b583b30447273c11188e0939f15ac1d9841711c31ec426b48df8722295a3d8c7b301e60eb204bc115071202643d8809715f121161d6902b0755025e1da856b082e1f741d1848508ce0eb404b81a320251ec608a8389013206f457c47af81860f6a0e9c5650d96074c1da86a887a301dc22443a38fba21141d14111876a237c08841d38aca074a111c3b308f223820dec56b174e105c3ee86a5090a119c06180bd0746027400d87b2813304542af8a0f01320f440de87af257d06f61e88099022a157c2ab8a0f08ba116c1118883037a) (ReplayFast.packedGroup 6 0x15cc90888c100c6391c26e8e490a764c7c416488f8d12223c0b5857324222304473806300c2139426f813b26123c5a473d30306d2239a908c5252421239e0b58573017e018c02f931f105a1a24341888f11ce4c8429d92c511820f6c26e83c71cd54c86344888f0d0602fc031805f06ca0f6c732531f8d120dfc447523da47a1a7298bc7951e454c2629d882ca60b0e441be88e326071a2444752fd89b622ac45d850111c54bde2f890d2a5eb093c12691ad876e0d723f3c1e723591cd61b4873482b305643f34b4587722d1246ac56d11a94bc6363867a834b158c0d252ef87620d72954c55f09a104d602b813484530a4c11452498102492284bc057212d37f602b8dfca3370d9495447e783be4742034c15f00d2405c3f380130006466a6dccdb900454bb6293844aa5cb0cd411b82b0a5c30edc96fc23706b54b562eb86db24b94b461db86a8a59f0e4c4bd52bf8a5a34f295bc62918551b1636286a8a4df0c9c1f3464f8c9a193a934c2372029411e25b80ff098a411c82f5267862a442a92fc1fb0b5543968728672a4b301dc0a485270325485690a869ca4a315dc3594b97817602f432c464b8662192c33b441b88362e5a51ac0db0141102620485d6935726ac7a483e51da116be2d78a3492c31ad44b04ceb8ae616e24b5c3c512d5235e32582ce83a7074c46b8ceaa37700b40d183aaa2030bd417b832f059d2d9e5b38389220141560e283ac9df346ec5d24db9876a41526dad1a50ced0b6e16d8f291b820b5c77d42db9b6a0b4c16d8db89b6b36d416a8ef8960b0f1c1e28b04a49f0f141cf5241817202fc19d41a5834a155a8f9c0c323e53bae0fe8eeaa45f01442eb5203a0ce0c4c19d5201a34a45da8f9c0bd067532a6654816f02b6352a8d7c0f50299331601391ae88a333142288ce0a3bf0fcc01651d9827e002c3e351d181d604fa8e6c117032546e61dc91b8a3930c741364c638642197261ecc63078230f28e1c45d08f941de0b290769ed70e441c08a7e993f3bac7c983e31ed5150e2b181a50a86319c2ac45438ac634cc2ab8461034a404a0e7c1cf0a86327a8dcd1b91fe9470653f83c1151129a61e38a6891bf130c25a88de868f0e241a351bf9e923bf41698f30a373043c1ae51ab871228ea8d4c10f0059433e03080bf219d469605d80bd0cb93f467ea8f950d5a3f42869c31f04d929462cd84a70ced237e1c488de91af15e466248cd87120e4452843a1878a1acc86983a0917b239c46b85751199130645e85011199103e2608389081d41562b491f29e97026c9284b45822e0d824dec9bd07122d124d6c2050b6d26ae1ef83e11d85267e1e0898691a7234c4d5857f133d26a64d6857513513b1676283df07ca3b4a762cf4b07c23b125b3d05524de2d9a880d26f0722248286fd0df06fa0dfc49a50df92fe0e3c53e50db87260e041c889229ad30f1c1e28c009abb35a414e8299050e3572527c8a9149e0dfc49049c58ad2271286ac0bd0421080e10180c4898313045fc4d338ac61552533cd3314cd433e02f8b9587b20dd23ebcaf30fad29961be8b828faf1f5c5324af387122e524d1c38915e5265e4cb85030a22268a4ccc50b1331432e4b7837712b12cbe59785030a22250a597cb2f0a1625024cbcc970a16265a864d1bf258542d659c8b430a0a253a852c5f90c062faa35ac69907261ad282bc185088d41569378966a08702ec1ed49bd937a2fe281bc2050b7d11462288c708fb70e243ed502b87122bba681c80b1a4d33b618983da973f188c8ee4af987022c1a578cb4706b525b629b8866899729c435741f9817a16720e7c4b70972326a011c1f90046073c4b68d031a09073e011896d03f22be469084cb111a008c4b681f915f234845788d23195a0ed40e78ced173e132a0e7caf903f2008c4b68d21039e132a803c21d20a93e7e1c48be695f33e7c0fc80230c4e0e4c4a4838920a22be24e0c39313813fae6648fb98a0e32527cfc1f912da008c9824f8d8232493a62ac66f20e51d6e1c389b483f331541c481f90c462f5c62a83930eb53c06288892a9db304ec4198a71a19213a20fcca7103f1388e8278bb283f307e4515c62314552bd61c9893894e30e2462a496192c22bd20fcc88d18aa07e45388b409bf314642694b47845a08f40164a71839e0ed45cf86230c622d1a22cc38114e107e662a8af112da07e431184589a3f0e2497041f9a0a2188c0fc4d1587122eda62ac02312da31546464d1197f20ddc61e4d039a0634361c48bd29a07008c8288cf7872626ba67ac38107122df2661c389175d32365ad86271a411bc637884ac99133b645ed4c0f8712303a63cc6c30c8d31ce8ec8ba4989f313c5e74c5592da3126318862316d1302e17d91a4974f0364335830120e52e662fc860715892d661c48bac8c8f191c3394b57867219da5a0c63123812c7e2888503133d2bc60118af10d8649fc65f4af18046045250ec4b90afe432c3594a1b86fe25724f9ca1b18e634524cec56f241125b60118cbf0ade008c1da9209022b045431086270c462d624a6d03707cd240e2bb85791985235608c853309a5234e2bb8579133922d61c389ac91530e1c1bb838512451cb631e872c9147158c0d391eb112f2d5c2ac488d876a2bc22f5c38706ee25ca0e7c3b5039d095612a85ea8ccb102c332470580c61c12415cc8917d9)) (q (ReplayFast.packedGroup 6 0x302285ac4350895098e1988263055d41368158672a08b14444d049b7863e03124d4c38517c9234e46989a9136d13f621c84fca07322fc96086749313251c0448988a057129c9334ffb876a0ea2538ca710d653fc625a90c30af214045384fb18aba15a40d64da18d4e0bca51ac03f1469145e92585650a2e013c2684cb781e6155a0ddc3651f6106d60dd81b51b41270e66d89c30a0a32da7d8c30904b93e3676383df1da93a7e03f807d1d3d3c76150821b06da0c741354f1789324b2a0acc4e102b137de064806a9be7078406b86fc89b315ac26c4c47988e33926f4cde91b1537966f28d809bdb36446f581b71bed37a66f981b71bd137966f281b71bd9346668c8f1715aa2b9c2fb8adc9a33346478e8ad30bfa2b3a78ec5f90c062b6a68cc6010c0e182468c4f179e2e34942ff8d1a9e2f17ec3028d2c9c9700cc7254eeb853601ba76cc03321cd3ae60b0817302ea352a759c49f25013a2629f81ac9c6707847194e4b851a019a69ec5291a79383e1a5839e9a7f05b40f888b11a7d368e03f807d1b4531ae0218c6a969725744ad857912d12cc606b915c93d327c44f44b2fa27e006c03c4b2d843e0c5c1354815902a010c05d90889653038c8994b2581ea053a591c49d07ea10ea590c5e3250e1cdc3ea860c845317941148426963b46d42138b1b801e005484c4af983fa07ec4894a95862a44247fd4a678c5a189c3204a4d81e2054245fc31f04e122f61c0838916e50de61bc8b2b117a40aa29ac489095d0946028825086f322f457788bf0d421a245838535163614cc1bc893e8a6b22fc3508a4d0a6a2c82526c8bf0d0e2c7445e8aef0d122c1c3508683165a15e481c853b127d22fe363839c917b22fc5268b2b11562c8c45e86c7165217dc3428b24917b29345958683165a22f458386a10d0e13fc58e90030a7614bc590893f163615e425a8ed8949b22f457c48fd805a042c1ae48e787620d82471c5650d96473a45fca41117a0df458348bd917a1a2459548bd917e290430088bc91b712d4281923c91ab047c29884d4917f1a2459588ab164617e445ec693164922ae11f85d88247048c47a48819102251c2868940911f2ce45a9850f129d22062898511166121e659790b4901f1a9c26947cd8f9a203a43bcfdf055121ce02891de90df41142a2484b85fa4aea414c62b15251d063108625152911b6533838506fa2e1a15fc0d91499002606c861b060e122403e80090f0a11b422a40098e821bf400482be904f0154877481784964bbc81a481585421e8e10d826a8f3f11ac95045e786d24602260c49107de10921e4c0f524a90d260f6915a85c70344035412d8dce439a029c48b212d005e416801700a605ac3418687025a0b8c46a88370a120e1c43942e380a61a1c341816b105a1a2443a8017098215e4440412d80a61a0c05f868907b61a1c0b588bd002e20b42d184ff00be0174802812d031e481c41b84c1102e14247258df0825b401400b84ff00be01740108019032a049a029c82d002e014c283812d071221ca096c12d200a20b400b80530a26143427f802100322d2c0938ff1104d04b600b8053025a20b4289850709fe22ac8268828825b20b400b80530a26143434a83811112413c4124053910620b400b84ff00be0174029900510ee232c28481951069014e00b887909fe20b497e8509209a20d200bc2e3109605ac441886f111e0b8c425816b102a20b40298907002e238c45d84b509ce1e7c3d187a10f2a20443e18f230d661abc2d585a908e60f241e58663091e07fc881401785c6212c44788bf0182136c2cd816b105a02e40308017025a14c441a821103fa3ae2096c88f109605ac17180c109b6166c00b834900c2017c4838883105a017445d812d0bce0efc1ba45e7914a236c4214349920e02fc030889b07b623f200bc88f109605ac1718907110620b447188bb1c1e12d440a805306c61a4c47c84230bd2179c35784cb101620443ca87eb0f8a22cc07783490b56041400b48e385c6212c44788bf0a620b8c425816b11060e1c41a48bf8182136c2cd816b120e20b405c806300c2017c4718fb11e3a3a2445d88bf10221f1492f8847209a20d41088eea911f0b8c425816b10f1212e171882d109621e434186890d0e21d4440c37710e521e644188cb10ef1a54707484b85c620b426d884b1106223c437c68f1c1d212e41685790d061a24442837711390b8e1c482e3105a212c975485d869649aa425c6950d1e239c43942e380c6018402f805d07120e441c0884b10da1a4c347837510f222141df92151d6617e444082af10ee0cd4171885d0c6621ba25dc0eb097613a2725c3c7111539262b68f8c81df03bc07584c49c8f14c49034e29896a139a473c5791109238e25a806300c2017c02e8f1d1d123ec445f880b0f2a130c46cc3f7088d04b6416888f0182166c46592fd1176008400c8835025a14f40808e28917f1acc357836b0bd2226c34988f8917b20b445e85790aee22fa41bc8370af220a2447c9070af2232a43ac88b0af22272432c36706ca392a429c12f032520b641688e3260a214c05f80b900c2017415782ad10ca0d0411b887490cb0184982885300ba0ab4157833510ca223c31888d8911f20b49828853047e223a460c0bf00c2017c80a83750d1e0f62447c8e310eb0e2443a482d911e018402f88e702d6) (ReplayFast.packedGroup 6 0x2c948b9902b201609d46bd831f1b0a361c0f38d8101b24a3a23bc0450f4a0fbc6c684ff091610846cb87430bc2361434d91890856136c27084dd1af2364c0bf815300f211dc34482a309a617d44e151898e86361433385e10f4a004c070877b0efa405c3e9918b04ea0a1c149908900f236046bf81571af241ac270836302811e963d28d970bc223fc333877d0fa6462c34d8275050e0a4c3058d811afe172c856c21b25e91e96070848b0a2a109c21285e509c213746c08d791b260c7c25391728a2b038402e877d20f614543d293431b091e96070805d23111456857878b0efa41ec3bd87b70f4a038424580c3094e364c26e85a1268a361434d851502ae40948448d7f04ea0a8c6c085e52336085485682591b0e0d8c05883db0d563b729a2c0d90cde12ca9a1c0c505f20c6c18f8d831b0208642f2828304b14d066c884431b114cfe2f082bb11fe4c6e98d860ca27f0fbc1f68d8b087e362284cce971b0644fc69c83e51b0a0c4c071933f1af601f43b2909906d208546bc8d7f22e60a9416e91f2a67f038c1898e971b06017412980c5074e23a41ec83630eca02040df8d8d0ca24cf624e85f49d2f01fc74b513f80b205cc99e913f00fe01f41b18d8311d235ea99ec7c721321b8400280cea27f09743b2908b000244fa533c2831b291d1e13f866b01b20c2c2f48499267a1d1c3ef8a6706554cf62f48499215e42f4213801525094cee06c830b05023c5a99cc0d503c6407299bc48b1b1d458e8b18d831c7a1cdc3b486410c36363499ac5532045458e251805d238a03846be81df1af213dc1b888fa857f029c2f182831c7a1cdc3b491630c360afc6c653338cd2178c14182fd00b2084c0068015000a08646c1831905920b3c16883a7065635ec3a390af0dca23fc0358d8b1a724ccc6c9849b03d209da999c063094647146c780e1091e2e9c0ee8d7ca2c7458c903c48f1b1d40d61b183daa03b19a42f1828304ee01fc03e800d1b0635ec80e83a706320b44165427785fa016484c827720e6084c10c8d7f05a2360c8148345108a40d215fc2830407178c0598d8f0e86362c031849d07ea408c9038d87040647146c18e3d0e6e1e4415f846908c1481e0f781e71b26154c6bd42039b1e1d0c6c5849d00c618d419186770cd20bf412982031af607740f281e91afa35e46c984f71646481c3498152a40f03840c08209055e1a146c8920719962b9a101c5e30166094c2a98d9303da078c6bc8d7d01ea080c90b8d831c7a1cdc3c88769096615f4322420381c202ec0e491eb0406419c157835d0d062d9a998cd8f0bbe0bf483e911f0916123c6c585ed1b2d41f6000800d20f94cbe0408489223d4cb60378d38a657154c233510d9af2059c88653298d56166a993cd950e870a643a1532587c6361a3a1c66b060203643a1832b0bc2122c99287df14cd4c96335830101b21d0c19585e10fa24c8e318860c8f030a8489a47438bc20c0433580d909161d1c3a1874b215e1e043c888ff0856191415f84b307d20fbc2bc84691b1a319c6c942519b0a0c04335848b04ea03646ca9323264a1d2419582d107be09446c353258efa1ba447f800700d5094678b8d81063a086c2f087d30f76183430886450b960e4c3558f1907b236249778250a6470194158532187ca35f298fc2871b291f863228edd0f6e1f828bdc6671b1d076e24780d3052e19ac8bd806e81270eec04981daa6130e4c4dc4e139c260e1c1c98ba4a60b25244c5c633131514e629c8be6a47b14442898ca098830cd491e4bfd878a310258ccc3107823162588c3c7078a2ff2582cb0516220f0458c499f933e25aa447c88f04e125ae4b589809a8f351c6a981651c7d351e0bb8d46987b35a461e488f8caa0ac2440c881111d38762b7847c9c2726341c4895688e3484c709446b88d638742388d8e88d711d42358d8ca6070bfc41350a781a6429c29a52fd82be050a975c3eb11fd4b2e25292f70be200ac21d52ab89164aaa6f4c07f1bd14b1e00e809ea58b0e2452e52bb89421182950c46b0a6a186c92bc7890f06115229ac46b0a69471e1c48a5ea34712943394ef78c92031266dccdb0c0e2aba759d23724620bd26b0c307238d355e84d8dfd0026109269fcd3f1dee0a746ab4d3f85220a4c6b0486590ca495a4ebcd3f03fa07dc4eb4d3f925607ec48448c58972139a458c8b11a7e23122a6cf8f07c23b9a23bc4770a9a3aca891c569040a25b2855c4b50a0613126f6d0ab1bd942c629488669d2710448f84df788224b1a6f4c305212d191e36586469b5b09941574dab8062184c6fb87d50dd506e66d681b91d251fb60dc8daa8eef0fbc09a46d18da237a2229c6110faa1cda15dcd7f0ba2362215cc59b040315742ac419f836e080209ac05b019a42c2076d0af084d021e3bf8df2810b079407683ef092213942a091a30fda448c3bb877b0e1e1e0c80b927d033e114c09f82b9057602140438134a4d71a946375267846e2d1292ac40b09090ea61d99255058a0ea292ac02d03520eaa91ec3b7046e0bba170c2e12129473e8e78bb4a4230e4c1c4895ea3a341fc0a051cf87f62e928c0c5530b2945760758140a2b7085413d825aa27f1b84033406da25a01b23b8c7750ee144ce0f591d0a2130e245dd49959946144c4ca49b18a1a14444d84a19943204044fe5103829a009c13950ef8c5e))) (q (q (ReplayFast.packedGroup 6 0x45cc2508d8f1b1a00f46c280d90cde14d2008cd81008a09d46ca85e504fa36442218d8907d642fc6c98497084e1df483d877b202e0da412d8011069109f66c781bb1b2a038402e84771b16129406281bb06420c549b88d86837706ec2218d911b2a10fc8c541bb9b2a36046cb85e30616011413a827d08a6364475982a51b0a1a6c30887cf211606ec12c936d2666361a229cd950882363c28a8d8a84fb45ec6ca40459b02365407084fd1b2e114c6c287d5204a42246bf804504fa0aec8bd8b208fab36542f1830b031605fc6c88d79050e1a6c1b4825d0e6e1f542f1917b0c21114e6ca85e306160a0c33485d11b222ca40bf8d790d360da4229825c96532ca46c58d950cd20a0c90d843f1d6735fc15d8b2089fb360427e8d851652362c25280e100ba0314190879e9653365414185d11d6636422e8cd950316486c6c784411afe17446c544fd9b2a0c546c7803d1b16129437b44519b2a13f40708b292112062c6c884512317362c759c4771b1d2ca613a82a11afe36542288d8b0c27363c2e8c5d108ee4d0227ecd95008a36240218d7f08a20a4c6c585d11b1d114602e80e1063a03146c784a51b2e199c2518d93090e11446c2829901b24dbc34d85a109661e2c3e886132316177c3d2843f0575114602e80e1063a031424e8d8d0946364c25282a316524a7481e867323c6062c0bf86a30d961b0c3638eb31b2235e4240820f07b213f434d84df03b20e9c8ff8450a6e30f7c6c2536f888236428a3c5e50bc6362c8a38d96a6db03646c7536b87c635f2383c1eb00ae0dac0068779217642f4008825e801b002c0068706a6d30c743a38d80a61f19ac987536783be078496ecd790f6b0db46c3474b80fe17c46c5805b1b2a031c05e80bb0f6a34e407086f71b1e35f46c2848b0cde0bec169828f20e60cac0f1874b1b261e440c192ab1b211ed66ca80c700660a5403586e10dd21ed43a48d8505f60b4c1958d718cde363a3dacd8f0f6a122c2478d8b0be2365a3dac0e51afa363c06380330bbe01fc3da8d8b1ae2136c96e9365860e17bc6cb52dd80aa20143e38d7903ba07846bd8d8706da23ea3dac0e51afa363c019860f0bbe088437086e90dd6422c3e987910f6a36042f88d971b2a0a54333860d25ba0aec887c43d1b211ed610b830304f60962278cd8f26ce031c0718d3901ca35f49b28d8100fe02ec3da8d8b09e209b41398275100a0c1476cc36f1b0d1ed60728d7d01c634e40af81df00fe01546c780c7017a01a42728ed909b6364c37086eb0dca1f1c3c89353060e361c6cb91610d7a197c887859a89e3031c0718d391b1e03946be802b02be077c02a80bd087613c426d84f51b223b646c985a70dc21b9438087b526a6050c2c28d8706c61aac82153678912122c2468d8d1b16364c27a8b22a6cb077c1818762a1ef055c0af814d1af1436617d82d321ee436299fc5e11b29465e26d84e5267d440e0f681e903c635e46bd8d7d232e440c69c5363863a009c34a869104e54d863ba870126c20d8c1b68d7902ca050a9b0cfe91fbe362c2ef842aa6b73654337832303e2039c0398075088236442d3817505324d6a9afc4f71b2543d624690f485730ae42ce535d8ec636029adc93325ae24aa8ecc78b0f0e42748ec5359a6063eaa37bc05d0ded4d5e1e9935587c2361a1e4c3c90aa6467c1da9074a54b363c0728d7d018e02f46c49213213e1b84375876f0f224a94256853f0b3e16942ca8d92a25b0a74213912d00dd4d4e03f83050ef14d462458489091e362c6c68d97269f17b4591534d9b1e052424584891b1636343498b22a6970f846be50bf80ba03842218d890882362c6c783eb0916365401e85151b0a129c06282f906360c7c6c18d810432179414190bea69307ac36e418383be07746bc8d7b030613bc59250e39b22060c8715347884e4c0e2f28d94a207016c6c280d9051a00cc03586e10eea422c8818d8105fa085499d82571b2e0d8c25384a11b26363490f84c103da07a426d8d7911f635ea881cd8501b20a34019806b0dd21d243708775090e4d1c2ef93491b2e129c2508d931b1a020426084db09ca13746bc8d910302440c592836d1af6361c0f39302a693361414680d906020944335923706560b4c6c15347a152363425093271b2d4d0e01991a6a637087c10d82f11b1e122c02d8d95007a4c6c6be533f82aa35e298dc21f04360bc407191151b1e0c446c1807f00c22ca432f82f50d4a0ecc8068c611b260f644008d870f220c146f951db891e365a8c4c21b1afe466c10f8d95087e176c15d91151b0635fc6c282f105a646228cdc21f1b0608840718d8505e20b4c21f8d950bb60aec8c4c28f1489270e07080e3136f35f41f28d848f4b086c150826c8f3f0f7c6c345d187d6122c28a803d0ba2361406c866f045217946c0831f0f4a12846c6853523b61e7a3d2c0e100ba0312307c0d300d50e3617f8d8684534c6c213403d8a2a11dc6c884431b120fac0c580e1091640946bf82bb007a0a4c1148d81054642241af801d21a6177c2ed842714ba24b43be838d0c1d145623b8d91088636241f5818b1b2e1d0c3338d85204a1e946bf447788ee14523d2c293267d145621084ff088911de070805d008a1e94007801507de363423b85150942270c2f289b71b01270e070805d091610ac26d84e109ba35e46c9817f00f2) (ReplayFast.packedGroup 6 0x34e2056c0ad05f203a40108027071a365c18683070602361c6c18d8521a240cc1d3839705ba35ec6bf871104d609d419982a31b2a031469c80331b1e14543078d8b0dc2128c24e870d1b2649f46c64711815a0e346cb83071b0643441868d87074e0db407b46578e2e05121c6c0ad05f203a4013838d094a129c2508d8b1b26363432b827306c61c446bc84e506921c5e80c84c08e23009c05682f90cae0dcc13946578bde02b21c6c0ad05f2008401380c5071a0b3c6c182fb1b0a0f4c3a58583a53e35fa1e9c657067209b21c6c2f90042031405680270bde09cc32b826d0cba0ce41e9838d1b0902be9449033075d02b617c8021004e3604185830905fa0c0c6cb8d871b0a360c05682c9223a1ae432c40ad9b020c246c382f9015a0f641858d97094236342528d8b07de129c6c983031b060c246c380b501d20e5c1d38d7b24fa1c448579346815b0c2c6cb84a11b1a12946c583ef094e364c6c783031b060bf46c283091b0e02d405880af015a0be407480270d560b2416782dd072e0e9c6bf8d7b042a150493e87110e2e1b543de80330b0634e42d2918aa4af05dc6c844ad891e363423584ad0c360fb492b537f83c643d22bec5e306160a2412c87370f221da42be53578c36360a009c31f006609d489680651b2a4e0403591150dc2039419c83330eea1c046be8173270e35e49c2801326fe13c432d8d831fde4d5c7ef53879afa4d541b686b920854e166be813303be464c09e818d1b0e0d8c1ea904325de1a0c4b052fd83d61b9402b912d26a6360c37087750016004c3e3830905fe36046c292fd1a724dfc91b923104ea35fc6ca9381222a4e0e1f080e51af94e0625285151b154dfe2ef85f10fca362a97ec21f0546190c59652cb83d6015c896815f26f64df437086e50eea1c0497e813d09b6002c00993791b2e4b2c6c5848b0fca4d4c2ef92371b054df689690e6a6f707ac02b912d0002001c0018033027a35fc385909d24621dfc2ef87e51b1617c46cb9379891e0c343bc42e385020b8a9bbcd8b267e362c1f5848b084e42bc3c58453100145ae6c48d8b07d6122c02d912d093e45ac6cb93771afa112402e80e30dee445489083131b02360c6c385e903c203b49a953779b16122c896801101ca34e488a8d810bd20c2c8b9516b893e0c5437b8448a2c31dfc6c4912d26e6362c24592ab07d645ac32f866b084e13746cb85df1b26458499253738b4e4dcc6c9848d26eb4d146ca53738b4e36549a2848f26e6365a256d12d1b1a11ac24484aca6e7018c1f18d8726b6402a9b8c4a526df0c5437b534ba25a36046c58215250a1cdc3c880111afa114c9555341854617d2993cd950a2a35fa839c07f05a641ca6fecdfd08494c860998190a53b123c94e528f85f20c04947529d83be015c89685a70cce4764259528f8dee36128ffc1631b21457e03786e10e02457a896c0d301ae44b28c5c0111af946261448d94a2e70a14946514f888636548a78d88a2e30b3c233839722e144b66be80111a71445e0688e4aa17f00444db509982ca34e27d5c1611af93b76385877f08553ace14c8d849ac335846ca433f867e36126b0c29d1a712ca60b28d7896431b8438091928fc30d9c6c347d587c6361215fc063018a471418e83131b0636046c2807f0432451c06882bf251d15f61858289090e128c24e86451b26363c6c680d3265e15f4259406d8bc201b421547cf894a10ea3dcc3071b2e0bec6c2874b09e11d9e1b68d7902ca44b2134c2890bca3eaa022cd9502ae122c6bc80451a72034c0c6829d01ca01bc370877504d235fc88a92310bbe42a42158d8d09ca19b624f8d92857707ac9a942699a720a5418880610a2a0312022cd951af20d8c1518643043609a46bf8293008a110c15d85db159d190e15183110c271a4c136461186da4d52306c2911afd174607291728a2b122c019860f0dd61e4437487d301a614546cb86670bc212bc317860c8a2b122c019860f0dd61e4406984a11b1a19b488b44fd9af211de1b6879e88a7199c6ca4451854605fe9938d84808b01146c385df091605fc6c082b71b0a0a8c1b792c0856f0044990417fa60608540088d7d01ae05840ef805d04b61ccc80b814321320f94272830b1b0a364c6cb80e320150116008934a807b0fbc21340119b2a00440228d8b007a05fc15086131afd09f61b38d7883771a1c537417f9b2a00f42e88d91008a462a01ec0451b16365414c8d85007a363a022c0450022365414982991afe36142f99230808b0044022817f037636141518311253906ee0dd8010808b00442288d8701c201146c984a3222a4dc20ddc4510f3d011613e8d7908a606ec2ef801108a2361c6cb86ad03d617446c884df056e1ee402242b7802248dc6c184531b2e126c2288d870d5a36543dd82b7093a363c6c686671ac10ade3dd8767002248dc6c1807f08a6365c24d84511b0e1ab418681eb00ae36540709189222a09bc6c283630cd243f432182b7174e363a229c011094a09f48c492f684fb0044228827d1b0d06ee00884511b0e06ec13ec2a326e106ee6cb849b002211446c386ad061a35e40f58d950ba2364426f8d8f0cce1f82022cedd1b1d004613e8d91002211046c5401184fa364485f8d93088636240dd804504ea36046ca80e10bca0fac24b84270efa42bc83d878b1c7a360c18d80111af2)) (q (ReplayFast.packedGroup 6 0x2b407480290e5e42f4387933f0ef10afe0a581a11b2e0c7c6c0831b1b06086418a8d8526da0c846c380c301ea35ec05685df0bda362c6ca828326821c5412c41a182960afc6c28313061e0c446c38d831b02068439783a50bbe0d9493943a583421cbc0a582bf1b0a0c446c083131b0e0c3c6c183a51b160d943f843a582960afc6c283111b0203d46bd83131b0e0c3c6c1839b075e030c014843b204e1a346c98d950d5a178c62d41a181ea35ec0a582bf1b0a0c4c6c3830f1b060e6c1888d81043209dc06180ad01d200a485b870f0582068430d928a857f052c15f8d8105930c743cf42bf94ce09dc0a580f51af601f405682bf1b26126c5ff936d1d2e360c18c92a31b0d0afe903936d04ee0afc6c382c91a7200449b542c984ee03d46bd807d015a052c06180290592362c2f492a2859313dc21d85df223d0afe9b6901d1b2909de0a580c3017603d46bd80ad0042029c05981e903ba079c6c98d7d1b0e402c0089243063a365c69c8d851b020a041018f171b15080e15f8d948297008438b8d810592031406383a508ae365c0a58d8d0b0e35f42e88d8504ee080c6ca427780420b2406285871afa483422b8d970ba23614335848f074a031c37c8d870e2e360407a8d7b00fa0f7413b458788ae365c90380f51af607741ee814b1b1a0e9401082c9018a031c38b8d8100b201f405680e90052009c05b87131d2e45c46c143dd88ae365c38b8bff1b01052e22b8d97074a008416480c5018e1c5c6c080f51af602b424a814b1b1617a41ee8d7d03ba2c721eec0c70573004478b8d388297052c35584571b2e12541d280210592031406386f91b0e1c5c6c0805901ea35ec0568029057210ec2ef8d9522f6492432281dd0fbe35f485e85d104b24ccc6c242b982961aac22b8d97092a008416480c5018e1c5c6c0805901ea35ec03e80ad09b6409c6c981e90a8202dc3db85868297115c6cb849500420b2406280c70df2361c38b8d8100b203d46bd807d015a03a432c8d8b0572052c81383dd1b260e5c0f4908524f90ae632c8d8b08ae365c24a844f074a008416480c5018e1be46c387171b0203d46bd80ad01d200a421d85df0c320ae46c9465988ae365c38b8d810bd21d2a22bc457074a008416480c5018e1be46c387171b0203d4056802918c619642ef85ed0cbe362c3a58d8d24461184234911b1b1e0d8c24584af224e09723a5c3a500420b2406280c70e2e360407a8d7b015a124458e81dd1afa00449468d388c33016403e81e90eca02dc1b1871307ba0e5c93e4457874a008416480c5018e1be46c387171b02016407a8d7b00fa02b40748029004e1af46c981e92446363424980b70df61c4c83d927d072e0b3c6c1915722490e9616487171b024a246ca42c98e2e360498f87171b0240cc1648d83090e016407a8d7b00fa02b41d28d8b094612742528d931b1a365c0f485412366186c37e86e10f0a1ef21d2c7171b0240cc1648d83090e016407a8d7b00fa02b41d28d97094e12846c98d8d03d215041f786fd0f0a186422b43a58432121c07a8d7b015a4a142f487371d2e1dfc0f491651b260fbc24f8d8c8593121c38b8d8101ea35ec05682c903d207746c98d7d094e128c0088d971b1634e42f491728593121c05e86f91b0e1c5c6c0805901ea35ec03e80ad016e1bec3bc871320f642bc3a58d97136e127424f8d8b0bd2459400a928504ea299c6c28027059e0b241d282dd06c2025c1a15165890e109a4dbc0f51af601f405684870e2e360402c80b70e261d2c6cb8779215e03a40138d8d059e0e5c93e8d930946362c2f4803c8f7b121c22b83ef07da362c6c4843f087a34e46ca9257051201ba3a5c0e9004e129c2508d931b1a26dc93e46f981ea35ec0748027077e1d2c8b287130df2129c250929f1b251be68b287130e9640cc07a8d7b077e1c5c6c080270df2177c2f68d8b1b2a4a243de934183ce02b4074802907363a5c99fc1a109224a2e29f84671b194a2614182891b0a1bdc69c46f980521d2c81980f51af601f405681e70e2e360402c92890df61cfc1df80272516360c10c82bd0c4e1be294fcd8d24fa0e6c3de5289a512364c24992db1b194a268c593371b15462e27b87cea2cb1d2c81980f51af6079c38b8d8100b201f405680b70fce364c6c7848b0912362c6c684f7269d1f9e2468d8e8e9740cc3a547bda516360a3a5cd970f7a03d46bd807d015a079c38b8d8100b21f9c37d907b0e962ffe2f18d948e970efc38b8d8101ea009c9458d8324e60d8c3a5425fa2ca097a3f3c0f50936126424a8d931b1636348138b228f7b365c2ef86930e9703d46bd83bf0e2e360405680272516360c1b281e7077e016403e82b3073649cc1d78bff0e6642f437a87790c7e1f9a36bc49904ea114469c933f0dad1c5e1b9802704e61c5c2f98d8a8e2f009c13985ef1b2e09ac07a8d7b015a108438b874b1a7240cc3de81e91b26127c6c68d8f071a0942819d12d1b1d26de1cb82ce8f7b17bc3a58d391b2e126413a85df00fa1b5a3a5c42100224d044db4717804e09cc2f78d9704d61c5c69c84511b1d1c5e01080c5018e009c13985ef1b2e126413582750bbe03d46bd807d015a1b5c01080c503ba35f4906910b04a11c461a4813d028a364c26d84e10b3636442d88faa8e1b0adc69c438d9b1609cc135906b0bbe09d49a08d7f2686) (q (ReplayFast.packedGroup 6 0x9c819804500da365c2f78493094e09cc0628363217607ac6c386bd26c609f40fc406d808a363c81980a91b16052c6bc80e9004e01b469c80691afa02dc2ef842b0ef61dfc80b86eb027e09ac1b18165028104fe0a58d7904ea04e60b2806e816f01b469c80a91b160084013826d04ea09449189327221501166c7800d1b2640cc13b8d7b0152362c0a58d79015a009c26d84e11b22011409c80b71b2e01b469c815f1afa16c40a28d8d01023ff436b85df04d902de0a58d79008a04e409d800d1b2640cc0548d8b00ae02b407480270bde124c2538273016e405c3478710808b363c819814b1af202b40748027008a34e40088d7d03be01b46cb85ef092609cc1b1909680db02a46c5802708a209ac6ca86430e863612022c0a91b16052c6bc84e11b22136c6c7800d1b2640cc13b8d7b015a03a4013813f00da077c0f58d7d1b0e16c40a28d8d034605fc05e804484fb06a41ec40459b2e00346c985b11b1e02a46c5814b004e09f4139826d04a20114108427d9b2e02a46c583ef1b1e40cc01385df1b2a1d9c3a1838d1b0905fe26d80a91b16052c6bc84e11b22068c6cb8021221605fa0d1c4a70d7a489a0a2c49f230104fe0068d9304ee35ec014808100023634873849f0aa6117c375859508d21e44889406d80ae425c37e86f306c61dfc00382730bbe1f92006c0a91b16052c6bc802709ca00346c0813f063a068c1b1827304d617bc13a8d97028a4db46c2906b054635fc6ca8d3900660594036414584ee35ec09f81a306c6009c0068d81063a09cc2f788e91b0601fc6cb826b029635e40f680a91b1602b40a241a3801a360409f814b1af207b40548d8b09ca09dc6bd80ad01d240cc85d807f1b060e9c868413fa066361c0548d8b01d2052c6bc827d06921c2c3bf909d001a36040f684e500ae02b401390bb26a6003c6c1842d062e177c24982731b2e1a5434786ad119d003609f80a91b16068c6cb85e9029635e40f684e5015a03a4819800d2175068e1cd8d85029635e40f680a91b16139413b8d7b015a03a418a90330926426c85d858702ae0d8c1b58d7d1b0e03941ea81a30415124e13b8d7b0052009c03f80811b06124c6c64587a066052c6bc81ed0152362c27280ad01d219121cdc14b1af207b40548d8b09ca02b4074936d073634e40088d7d0bda365c2c3864582c2426a30cd14f1b21161e013807f1b06161c87f45eda6da052c6bc81ed0152362c27280ad0bd2299c15f458784ee35ec1d3932487374db41cd449389420b3c0d484668737052c6bc80ad03da1d8a15fd1b5163610b20a2c6d71b1d04b62d88210815304b405485f31b0104fe0a583691af102a60a58d7906d202a2096cd8f0052051421d814b1af202b4010839b1b2613ac09f8d3902ce04b405981df03d635f46c39243057e36121d2c035225a429c2578d8d08d249d215fcd39225a3654775866f05361ba437587490f220cac31984ae825b00a40a2843b0736364c275814b027e34e40b3912d09b635e405680e9025a277415f8d8c827f00a40a2843b0736364c2758d9109b6052c6bc80ad01d200441d28d7d1b2a077c94e813f1b2e1c2c9b8879126e636121cdd12d0052051421d84db029635e402b80ad01d215cc0f6848d025a34e40088441074a35f46ca8d910b6e426c8ec88010b461a1c0df85fd11c904b601481450876136c0a58d79015a03a41cd813f025a426a1cdc14b165106861d38d82828b02a41b1814b1af2009c061827306d23602054c14b1af2015c05680e90152121c251849d094a364c6c68d8f1b2e07b4040912d0dfa42ec3c884df1b2210f46c48d950cce14d2054c14b0736405c37384931a7202a46c081451b0a115c0b3843d0342362222bd36d1dd6365215fc14b091a364c99a80f6828b009c0a28311057e4452054c4931a720e6c80b86e70e1241ec05682e308ae3614054814489270e6c3858791002210fc2208d7d1b1e36448b08d85028a4dc48ed4457815a46241eec3dd00d50b8e14082e307bb001412b439b829635e401483dd1b0e115c05380b303da077c0a28d931afa36140088d390736360414085870876124c2f6920d0407080c6cb4587829635e407484db09d6059c0a04493828a361405680290876177c2f6825d1b2e1cdc33587910ed212cc322859f26510e6e053831d0735115e0a58d7901d204f41d2909887bb052c6bc80ad01d200a40f59271027a136c21d85df074a34e40b3843d1b12363c6ca9351006a44b40a283d31b0a3604337829b0be2209c33b885704ca22621e9c28920fa1d921d2c011088247fc6be4145829635e402b80ad01d200a41d2831106260c3c6c08d871b0607ac03f814520661de21d2c14b1af202b40748021018a1bdc06380e51a7235f40af81df027a425c096d017000204b21cdc14b1af203a4014802703da077c6c98d7d002234e42f9826d087609d426d84eb02ce474403742bfa40e365c2f883d284fb052c13e4145a13a42f40a2915324e509de0cc814b01ed06868d08d94829702b4074802901ea35ec03e814b04ee06846cb831506420c6c18f8d851b0e360c6c0936d0736016415f83a51b16462c6c992db1b1a49f42499084874b052c0d08d97062a361418f8d8104fe0c846c3831b1b0645d40a581a11b2e0c7c6c0805901ea35ec1908d870636360c1cd83151b0a4db413b80c300fa) (ReplayFast.packedGroup 6 0x361418986f68307365494780111afa060c05981e103ba361c6bd917b22c5060e85f928f00ba038c89086f71b060c4c6c383651c7a1ccc37a872f0f060034160873103060f3a160ce3d0e5e42dc10c83c5058218fc12dd0331d2d060e6bd8397036214fc2a98d8d092a44fc3fe4059a0660adc6c282a51afe0a8c6c0821501c609d46ca80111afa017400683d50dee121c02c80b106160c241818d8f1b2e361c6c193710792129c8a38d8b1b1a364c1f785a5084e1dec3be87b720f6096c1b191970b0a16043558541236e35ea02ccd95056e36141ea86f7090e0a8c6c08275002235f402c8d9726e2129c6c58d930bca078c58e40599b2a0adc6c283d50dee121c1518d8100b20a946bf8275002235f42f19287217a0f743bc81e31b26060c2518d8f269636421eecd951b02178c31a8081037e4cf46c643d5856e36141518d8104ea36540088d7d05f20c54189830f1b2e361c6c185e303c2481c74b438d86424c920b1c2fd091617949a2878b215e42f48b3400f8916077c0b184e1071a003c6ab438d82c60e321e4c4a126dd0e6e6be81e303ba364c6bd849f079246021ccc0111afa00342d285a721c6364a1c6c1df09c237f20a5c48b229902b66c58d8105fa44b424387471b2e12842538d8d1b2602b49818b1c815b00340f181ed1afa35e400880ad1a7213043be877f20f61bac03783dd02ae052a199c3231b2e12846c684a71b260fbc040821300b644b4243800d04a6086c10f8d7f1b060bec169833320e61bec3bc8c0b0cde1cfc8579063084a109c30e919709c6139436c8d7907321ed2199c0c3062e440a15ccd850cde4db4252849d1b2e363415c821b043e35fc6c1828f0e890ae624e8d8d0946364c2528d9726da0034139826d04ea0c5c15c870c862f07b40f792dc857301540408301090e4c3c4139213005e0fc4809427b84be364c246912d246235fc0198277094a12746cb8d8d1b2a0a54333806b214e1bac6c4879109661684887425f894609dc13d84a300c201546c282b9087613dc6bc816708ae1b9418b825f01890c5e896831d062e0c7c6c38d831b2e07ac03f9378857344b401583e907e20fd46c48d8d09120ae413a923721a6360c6cb866b25410ae61f88d89006a0fd46c690a704fb19bc6ca427b894610f42758d89164600d46c68d9504ee361414d866f214d09de88a801381ca35f40b992311afe00cc0728d7d1b1e0194063800d04ee4b047ef82750026360c0338d9709e21bac2298d790f2220048c78d9284ef36540728d7d04ee18446bc4277818e48c46bf829500de1b8438080e51afa0d8c278908d1b0635ec1f09237043e361c199834484bf361403280bb111e0f7c76c4251801a136c2708d7906da05520bfc28105fa4db400686e5217a01bc171815702ce052e1b1814c827f0a049b69330825b35e40f5910c816f05dc03740ad801a136c26e814f03023642054c00d029e053426d84f706c6364c35690fd0fe61cc41cb853f036235ea034c1e3243d0116991832a801b02a46c593371b1e04b409f8d97092640cc05b814b1af202b4074800d1afa077c322400d8152362c0228d81004204fc6cb800d1b2640ac6c28069002234e4981884a80d304fc6cb80451b0200346c9802100d235f4008902b1a720a046c24069825a04fc6cb8493206602dc0228d810152362c0a58d7900ae02b407481df00d2426c3bc8d3902c642bc30c413f801a364c0969033016e02a46c5814b1af202b4074801b027e36146c7817f04ea09446be81df00d234e437b80e3093e42246c681570102426a128c17f04ea04b40068d93004204fc6c280b7008a360405680a91b1617a4008910b01ca34e424f91f30686489413d8d8d0cbe1df46bf87bb05ba4d5c320417f8152362c0228d810bd240cc05b814b1af202b415f81df057235f209fc0a91b1601146c085e9206602dc0a58d79015a299c15f81df1afa004469c933b1b1d04b605b80451b0202a46c5814b1af202b4819812d1b2e17a43838d87062636149b48d8e825b02dc0228d81029635e405680e906420c6c6c38d8303d60dac89740b7a06602a46c5814b1af213846c884db008a36040068d93015a02dc0ef81eb1afa361c00881a31a72365c1428f16816f052c6bc80451b020da409f8d870152362c0a58d7909c2364426d800d1b2602b407480b7025a365c24981a31f56425a09fc0a91b16052c6bc80451b020dac05b812d1b2e124c981814b1af202b402b8779217a42bc0228d810152097c6c5412d808a36040548d8b029635e402b80ad0bd204b43bc90af217a097a096c00d1b2609dc6bd80290102363424f932a816f00346c982771af600a406180b701024cac6c640b7816e361405d80451b02052c6bc8057015a03a400d8779212e42f40ab812d1b2e0c6c6c1912504ea0a048448d38825b02a46c580ad0bd2299c12e40b7808a36040548d8b029635e402b80ad062a0c3c6cb8d830bd201fc83c9272808b01141888d85063a361c9b58045062e360c03f80ad062236149b6814b1af2015c18e8d8703d61bf43c2831f1b2e030c0068d9304ee35ec0548d8b016e136c2708d910b6205142ca8d8d0a7e1fd205bc0111a7201141888d8526da052c6bc831d1b0e07ac18b8d8300fe02ec0068d93015a03a484d806d82ae04b40b34045801a364c13b8d7b029635e405680e90042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x363c09682771b16018c02c82111b020bf40088d39050200340aa814f06c6055c10186e12116449412b825d1b0600142ef8b2322aa03146c68d890636060c6cb4203802234e402c82111b020a049b6806e816f02dc6c841ef83de361c0df812d04ee362c03180111a7201641088d8105020a3c6bc81ed1b26402c101428f9b1e04b413b8d8b0422360402c80111a7213cc27b8d911b2616840bf878b26e907be0df82771b1607ac0f78396837f0a546c1812d04ee362c03180590422360417e80111a720a049b68055051e1de40408d8d093a031418d8d97037e177c83e41bf842236045ff81be852b04b402c82111b020bf40088d3926da015403f8779051f004469c8059042236041408d8f0dca0a246c482771b1610f40bf4289806a183a09fc1df1af904b66c787e71b2601641088d8105fa4db40088d3905020a3c09f812d1b0e09dc6c58063091e402c6cb413f851209dc6c584eb1b1e004469c80b304ee362c02c82111b0212246c6813f16450a3e13b8d8b001a0a54147814e852b09dc6c5800d269a0554147c4f705131f9c6c942838302053a13dd303057d09de6c780590422360417e80111a720a049b6848b26064a32134d135235a093a108c21105920162108cd8f00c2016419180111a72365414d80c504220ae46c587431b2e0ccc25384a104e6364c6c68363062e13f427286570982000c13b42119b2a084421a8d8a8423177c24380111a720164337936d0e86365c25384a11b26363485490af0efe1e2c375934510023bac2cf8d7d02ae084202ccd8500b2365210cc30f107107a6596906b05e9060e23590a707da183c31b86e10ede1152076d0f71af902a639586e880b3004469c80590bbe03b413480590bc617946cb8d8b062a1c1202cc05900be01846bc8d810306224c02c80111a72060c02f8d790d1223e40b2869b10623644054818c83071a4c02c8061002234e46c0805f1af205941b48825031a064c054c537041e414400b4059802234e414e80591b2e004469c81e9043236042fa830b030644840628d8320660c4c71e8d870e66422c37a87b70dc201bc0ab80a91af207ac1b5920707a508660f49115086a362c10c858284ef1dfc375860e83d3004469c81e904d3360413b92311afe08646c5827b1b1d08660088d390a2a363a0f4c0591b2e004469c830b030644840628d8320660c4c71e8d870e66422c37a87b70dc207a46c58499251907a60088d3900de01ac0ab80350152362421e816683070c2c0088d39090e40cc9468d8b094612746c78d931b1a199c997857d03d207bc10c8d7b1b0e360c1d38f0b042a35fa02cc0111a720c546c780c5225a121c25284a1094e362c6c68d93215202043be90af20f6016407691a7006635fc9188d81243a38f46c38d8302c73c2c81483a7255d03b60088d3905120a546c092311afd01666c780111a7212846c684a51b1642a43be907b215e02042538d93090e44b418a865100b217bc6c04059802234e490e8269206a361a008c05d0306365c00889c3056e361418a8ef700b102b61f780ec80230b046c58d95002235f41478d810bca02b405d80bd018e038c9448d851b1e058c17e848b0732369c58e40ad8582362c6ca828f1b0217940c18d97002235f402e82d3015a361418a83c91b1e03146c6848b094e0fbc6c9842720022002056cd810582365402e8283067e03140568d8e867f060c6cb8011071a35f2169cd950cbe01646b88d8480b3060c6cb8059062a0d0a147c2c11b16060c6cb80591b2a00446be805d063e22fc91b90d30f4a4d9c6c18d7f051e03146c7931b05a6197c337833e85a700446be81831b2e363c2538d93225a01fc1608d8b00b6016487a82fb23e63612147c07f0582362c02d8d95018e038c6c28d8f05f60b4c147848b18a90b060c18d9726e236141608d8f00224d6c6be4397a6be35e2160c1831b2e129402e80c5002235f40c18d970642361c9b887d4830701646ca805d001a060c2ef85e30bc236046c592371b06363c896848f0cce0b046bf8043043600b41f483f107ea36249508d8c858336540c185e11b16178c6c085df00b20b0405d919b04d90b066ca80590306177c2f08d8b1b1e199c247912d0bc6360491b8d83060e00446be843f088236246c885a7096612b43c7849d0e9244546c2828f05a60caa0c1c1831b1d096e180877883070b046c881831b1636543a18d850cce44b40088d7d088636240a59377215e364c3c5916b04b50b0616081bf0306362c6ca8667225a126402d80111afa4aac3c58791215e109c21583ef09b613742708d8d1b2635e41cd849f251e1bf2160c1831b1636543a18d8501c6199c89684990c6a00446be85f5222a0b046c484431b224aac3c590af084e10ac1f784dd0cda3632160c1831b1618d42fa8d950e86361407191150cce44b40088d7d02964ddc8578d930f16127c12dc5351b19060e0c18435030636546c78667002235f42518d930b4a096c68384410b6d096e31a81831b2a363c333825b002235f42518d930b4a152c31a86730d8e0e44684425b802235f42518d931b1e169402c843515b6152c56241839b2a060c759818301c6445498f8d808307060c6c082b71b0a038c88a4183802235f40c18d930582361c3ea81831b2600446be81e309364a3c02e80e32242096c6c142c1893636540088d7d2672) (ReplayFast.packedGroup 6 0x184a000c01500b23604000836f000709d40088d3920da1832000c0071af2004469c8165000e35e4001813f002a01646c0836f000a4834001812d0dd21f4c3a486e10e72001c6bc81e51af6005402c8d81000201b46c280c7017623a46c1800b1afe19542ef8d950cde0112005c21721b1000e00a80591b0200040368d85000e35e400280c7002234e402a908f005e000c01a8033212e36246bf836301d900060038d79000a031c05d80111a7201fc03e80ab0002002c6c18d7b00ce0e9c370870122ae04f202cc0071af24c7c02c8d7f042a01ac370908b06d2095a035c0591afe004469c8033263e01aa02cc0111a72001c6bc816500de361498f8015000e35e400280bb002234e405b805903ca07b40ef8d7b1b2635f4906812d0dc21bac8458791028a362c99d8d9722361af41b183d9224a06820a2c005000e35e40ef8d7d241a07b46c981e51af64c7c05e80b9002234e400681451b1209f41d2414580a20fc4016821304b213d42ef9154825b001406380112659016698f8059000902de0038d79000a031c0088d3900fe01f40558d831af64674840406f800e35e400280c7002234e40728d7d03be1d8a036c0071af200140728d7d03be016606380111a7201548384015800e35e400280c7002234e46c381eb00b236140728d7d02be00546c091891b6100560038d79002234e400280591b0a03946be815f002a361c063906b1afe00cc036880500ce002c590406d802234e48358d7f006600140038d7901ca35f40af8d8f03d6031c02a8275165a360c9a986e526f9016600a80111a720164146828100de35fc10d8d8080b3001406380111a7201540038d791b0e07ac02c8779217a1f1c370806d1b020dac171406d802a001c6bc8d8703d6004469c8055000a031c02c87c70dc201b46c480b7005e00cc6bf80ed8436001405d80b9002234e400682730bbe00b48ef83f11b1a362c8488d94816f001c6bc8d8703d6004469c8055000a031c02c90a280db004469c803500d9016600a8d87000e35e400280b9002234e4006807f010200040058d831b1a01646bf821d10e63624037806d0dc21c040b2919280df001405d80111a7209d4140826b1b0101b600280c7002234e4006828900ce483407640599b0e004469c80071af205940088d390016001c6bc81eb000a031c1b380b6802b361c00a8d8100b201b46c4800d00fe360c10f80811b1a001405c88731afe01f46bd800b00020d8c0038d7903d6031c0088d3900de361407380b702ce04b4370870124e2136c21e8d8b0692364c2d88144825b004469c828d00d70014063806a816f04f483f8e4a80df001c6bc8005002234e407280131afa09940af818d0522206a036c059001600041b180071af207ac00280c7002234e40368d8501ca35f40af923521cd01b602c800b000e35e40f5800500da48349b5406d86c6001c6bc80111a7201b43808165027901b60088d390dc20a5c14440599b1e001c6bc81eb002234e41b180592142361202cc005002234e40038d7906c603940098d7d04ca4b2a00ac00704a60dd2003c0590d2a001c02c8005002234e4036800d029a001400380e500b2004403780150eea363c02c84db09164c0c215406f832e13cc6c54015800a001c02c80111a720054036cd810d22004a00ac6e1002234e41428005000e03946be80c7002234e40b9806e800f01640038d8b09ee364c2798d91002234e46c2806d1b0205fc3c58d8f091a16849ba40079b0a01b46c082fd002234e4140805909b6001c370877521164c0c12c80150851001e0088d391b0a01b46c08281000a031c006800721da0532003c0111a7236140368d810502016426d8005018e0d8c0038d9309de02da003c2fd002234e41408005092e04b40f18d7d241a183c1718007230a1cda096c005018e09ea036cd85001a01b423b814c80db016403684fb1b1501b602c814902ae361400280c70176004469c806d0dc2392c6bf821b04d609d4037406d80b2052426d806d1b26004400280bb025a177c447412d892e1dd4215406d89f20166006815500da361402c84771b01016602c8d8b260601b46c282fd002234e414080591b1600340aa814f269a0014063928c80db01646c5800d02aa053c9a6815706c6001406380111a7201b46c3836d1b020a1403786e121164d62036d383000901660068059050635f49aa800d029e01640088d3902aa4d340ab8005087a0a0c07392a51b1a365414e8b230bbe3624063909f0dc2422c1b1836d1b0244948ad8d8302c635fa02cc00d029e00140088059241a065a02cc00d029e0014008805900da361202cc0591b2e004469c8d91001a05540a7934d02ae001406380bd0646039c104829700de1bac3c893750b42364c2cd86bd0f3d01666c8812d00b23612096c011001a053c002806d81ca065a02cc0111a7200340aa814f02ae001405e832301ce08240ed85a11b261a3c2cd4005802234e4006805904ee362c6c781bf000a128c2528d931b2e078c0f68d7d1af201b409682831b2216840ed412d837e09dc6c580050946364c0f6828f1af101b60df82771b1600142518d9303da35e40088d39001a055c0bb814f09e63642002c1bf002234e40028d7903da077c6c98d7d00da09dc6c580111a7208446c081bf000a35e40f58d8700c647146c182030dc2422c2f3400583de)) (q (ReplayFast.packedGroup 6 0x2f5c0fd89fb03fa258c15c8bf30a0e14347118bc0871b0e3415c8bf307022e041518bd703f627ec0fe896303e221f43008a6100ee4b54084814703190e3615c869d17e50b8e15c865f05c61a7a1b6cdd70aa90c5e07c930085730ae4363831686d70f1412942b9a5920ae21a8c85524bd0d262e085c90d9d0d1642e8b8e862f0c5c5f8433fa462176218bd2e30c5644ac5d0425797662f0425a82a317ae143434c83930d3e258c12b85ab0f821f0c3ca87a11e46139c1fb842107a1095e34c869f05c60a8c5eb83e107022f045d9887d0cbe0c5c05e825717ea1b0c3278672862f197c5e08bb305462f5c12b831717e9095e28686b304ae4a5c4058473262d0cce1f0817e86371b0c33d43178d861a6443e869f189619ea15ac57305690b26226915508950ad61518bd7061e136c2cb82c9056a13fc283873d17e50ad618782a309b6165c16482b517020e041bf8bf312c60b2e36392c8856b0a8c18784db0b2e2f5c5fa82cb0d6620443e2925f13f60ad41298bb30d122fcc1c98e4912c50ad61518bd7061e2fd426d859705961acc40887c524be27ec18d82a317ae07d40ff83e503fa0c3c26d859717ea0b2416586b310221f1418b8b8f20ba0d8c40687a110161d6443f819907420e7c2cd867f06a2121c25384e9212e0c1c15a86891e9e173c57e431b8546165c2b18896862f0a8c5eb925f114627ea165cbf5077e0f841e28e2d171e0b2c3e187fb0d1202be43e8bf30d3e0e4c349896317d232bc5f092d5028e06a4057837485970a8c2d58bd685932fd41518bd717e20c5c18d8bf305920e045d08b8105961fdc7f28c81056d0c6e18d82b98572258a18dcbf10666202c40687950f420c6a18bc2a317ae13fc280831717650b2e165869c86672fd41518bd719021a145f4431b8a760a8c5eb83171766140425a8f2309ce0fdc2108444862f4aa420892e2861f2f04186c69517021a1c986430b8d2a38b2181c1fd0a1e16aa151c2a320062fca151c69905461a7a180c40309a10a8e15182e397e218b431592e315fa2e84169c23b26290b06160896307260ae45f942c1858244a2165c60322562f82164c62b17e10b061518bf10ace18ac5d042b98d120ae215fc7bb0c810ae61bf8b8085470a8c29b896320060e4c5f942a3a0061b2c15185b725ae19cc87080e517e621f41c98963018a129422580770d3d0ade3498be885470a8c365887d0cf6403419c869e85470a8c3418bf485471a1435586cb0ce6129c872429f958e0e446874295864e0a32147d2ff06ee0e2461d428d8e5a2d7a144c2891a5a18f469842898c7218ec69542839a3e3442140cd2f1a6e18dc69a427d8ac21174203848284f70a8440a427791fa046c1ae4265a09a19ea12fc07f2181097666292b484b7066c0fb83c120be472c7074259870a292a12bc4b50a0215e48618ff104a6210c94b880d0fd207fc3d0870b09ce1e4424584ae84a7140445242518d4a19d4698421f8a0240c210acbc1171e059e1e290c282c7059c0b142138d66202c3ac87ab20c1084600e80270251080e05d820a83df12142b0846708fd078e151826c83b703848e241bf848a176a0d1cee11d5a06dc6e841a181ba027e023809e830716bc644417f8aee48b42a2417183a6345a0b3c2871a7d058e69f828504f2356a0afc5e109cd05267d886c4828b1b2c7f6413f8d96148209cc11b06bd04b6016810b25e904461db91f881db08242de40b78052007c09340ab915a02ac2888513192502ce4d8899481630a8490d40ab915a3334456850f1935024e333866b1ee101be674890319f501b603689b5133614044d3406d80da2c7c4c8406d8a1a263a035c06b1c8205946aa406b82e605846a640679d72351a02cc51d09a501161db810f23f100d62b092d0805f102c26c40158c0e2aaa009c6930702004c828839312e9004e34986850b5d0046812867a801b090c0928360801703cc0884007995205a40bb8170800b035412d400392d60f1c4cf4001800e35e400987e100260d8c01a8d810016001c6bc80111a72000c6be815f0002001406380bb001a00548358d7f00661ee40338d830dc2087c3808045237a4e1200ac01100060052009c0351b02001c6bc80111a72000c6be815f00020014063800d0026361417d82ff1b06361c6ca821f1dd6011437090f91af5004e01a8d81000200140088d39002600bc9b28d82805f01646c380351b02002c0038d79002234e40018d7d02be0014063800d043e01146bd90f3005e00cc6bf829f05ba205a02cc0051b1e00d46c0800b000e35e40088d39000635f40af8001016a02c4063830d26f6365c03386e125fa16b2022c3a7242e0d140d88563012500d60018001000a02ec00683090606361c6c180351af60e9c90b81b10ac6024c1654035800e35e4002800b002234e40018d7d02be031c8af400b80223582001c001000a004469c80e51b0a0bf417f8d811b0e00d4001828d001635fa01ac001000a03946c282ff1b0e0bec6c183011b2e0bf46c080b50162001c6bc80111a7200d46c580450dc24d8426d825109ca36440d18d92808b00140088d39000e35e40638138806b000417f8d8705f6360c1808d9705fa36041b78fe8802b039c0024001800202cc0038d79000a031c0088d391b1e4d7499b8d8b002234e4246848f1b26365c2f8825e8017001405d821b04ea) (ReplayFast.packedGroup 6 0xedc34387d704ea0b44041803705e20cd414786290c42089a03ec22b047200b202ac0c9247500c616983bb076e0ecc35386a505a2147c1e186ab011a145c92581271e2202dc01380f101e6015471a80570a36145c2da85bf1d621634101926323620f6488580c701c236a47538ea31a9e0bfc0f58031097a0a6c757405587760b441db82d30a3e02349258f1109c6080c35286a707861aac28b812701e216d42c691b107660f6424a8027016e498c070910b00fa146c2cf8265016a040402a829ba2da4a02080c6910cb502d606386ab09b62e5c227849500fa02d46ea8d9b1bb237046e48dd300ae4a6a05ac101016a359414d846f0de21f8a14dcf8b05fe3d8a02acf5d1ae63f147de8fc3053601541a74101892a124c2448100892b079c0f28e6a82033a0c6ba8fcb03ca1254080449380fa04046ba8d4b1ace35dc23780570cde12c2080c07d00aa00c43bc84bd213a3a0c7c583c724f502361e186ab0936147c16983bb076e1a9c352812b0926163426c805f09ee040470c85bf00b60ecc1dd81af1bd6017c16882030416403c8d883d91c42031c0728d45247200042458e050062079c17f84bd011a131c70f410187660eec0d783b702561aac2718203236204041ec923889c71a9c26ec6a50b7d13661d983bb07861aac28f86a70d4a1364833820b0b7d13661d982d30776124c0d7858d076e04ac1e1849b0a3e1a9c35282d10b7e082c06380e101ba039491c84d902030f1407ec0fd0202255226ccdeb1bc638147108d450002079c02b82ff006212f470f84c7011a122c27a8e18898f11a423a92811c2912f623784c681fb03f407f8b888787147c35386a50b6a147c35386a50b7e0b4c1d9858f07760f0c24d851f0416039425e8387130d131e244808c897b163c10183d9035e12f4753819b116912f645a819b095b0f7c75143c38936147c16984db07760edc1d984930ae6163c2c681af17a225a45c98887110a07dc823819b176e3a6428b924b0406082c09380f92042442c1ec8eb1018e03a412d905f1c6a3a8c753871905fe0f0c82090bb0912151a249c51f0925126e1dd83b70d0e114224bc1f119d5124e35386a50b6912462488a1901fe03f45da4491933624740818966891b1d6c5ed44879ad234da23bc3c11c1d11ce1e283c1140d117e22f8ec10cd23ba222fc66f0cce3b2222bc629174511561c492fa88a34a0c228839313f911461c39282886f26a456a442987123f721f6cbd303f627da1e7c6290c420fb2169c69505a50d461a8883282030f3c5048101121d0f3e08180fd13050b4e1db8429079e115c34382d30fad0f3e1db83cf08aa117c22886230b2611cc436843688e70e243438c3688a32df41c48687185d0f3e23983b70776114422a84870c460f3c2b98589106620443e2837717a627dc5d7925f0a1a1a1c5f243cf8d4e0ecc1db855708ee1a1c1e74487876e0ddc057448386ee0e045c8447783321a941e690930ec2204c6934473876e1a34343828288bf0edc21484578d0e10f222ac4550c52188497392e288ab4b8c1bb8453985a188c61a4451a2da10a41db86870d2a10f645e8c72842b085451081f7136510a63438428886f4474216c6a50cf510a62168389085110b63158625085a49ac698442d8c4a2b8c1c284298c4a0edc05744258ce22f8a210cb1116310fb646480ae87bb472c1ea43d3a4220f4a1eac3c5218d0f4e4df838717c90f3e61c8b8a874f06ac2ac43a5897215fc27343a183a633f208ec10d023a00b2065c1dd0195003e06b800e863b009c18e439f8922131a0edc05d03b5078e18881e287370b94803439980861e02006c3b700190e5e0bd914a834307440d0407b80f6368a1c6c3b523750d3e2478ba6863b006c2a1430f8036441a186c56123850c2e86d90de860f1b0c63042e3981e313a0cfc0dd2529032e065819e857309bc136836305f2425a15bc649086a4ab215ac56722850a8e3658afa84bf0c741384257a322479a10ac1fd141507fe08f805883eb2a843038cac815f0ae45f9825f05722fcc1518bd717ea02bc2bc8257178102be15c8bf303fe1a6c1878bf503ea0a8c5eb85ab015e14ac3df40af89b60ae45f98bf503fe07d41518bd70b561f0c3df83810ff61e847f28b81042a4c4c34980af17d22f2c2f088c483ff0ae45f982a317ae0c345e08507056a2fd42bc81fe856b0ae45f9825f87024c7212bc695260d07fe15c8bf303ea0a8c5018bd683eb0ae45f9839705c62fd412b839903ea0c2c90a41f585c62fd415c8bf3072e095c1cc869d0ff21d6415a82a317ae0adc5f081fb13f607d40ff887b0af615dc5e5856323d6155c3188b8f03320f1492791ed1fce0d3c183825e84af0b8c5fa838d05722fcc1518bd7178215e412b439985462f5c0fe8963056e2f8415c8bf30bf22fa417182b5086e4ba498342e385c62fc436182b717c20a8c5eb81fb13f618bc3188ba11fe62bf21c6c2a317ae07f44b181fb13f60adc5f086651de10ade1518bd703f627ec0fe8963056e2ecc1a2c56d023214c48fa42b7856e2f041718bf105462f5c0fd89fb05722fcc25e82570af215d45fa8bcb0ac63f841dd912b0c290ade34683970d222fa41c687f71fca0a8c5eb81fb13f60adc3ac8bf5056a1a545c08e2d24a22f2c2b191eb068a155a15bc39705722fcc3fc8381071a0adc5c043978546))) (q (q (ReplayFast.packedGroup 6 0x337c2818cba84f7036c17f84430012032c150821b00860174596826b04f641b495e80bb01861a141c186a50d4e1a2c3eb92ef20a20edc1cc8053013a0a0c92e869106f201e47308e551cde367416a8b0486f3134c33b81910b7e03d487585590786125c7ed809306f205c21c1c68506ba1f5a1b9c081010e00f217fc2a10436010c1f982ff165a09ac06182bb226a093c1db846108f20bca15dc3f305750bfe1f980090542086c021869304da030c97a82bb881a1182070c21b054211ca06dc4b120d5032e0048443087e0a8410d80e1165a41ac135827b20da4af418f81570d22032c7d68e1b1f763d5c79b8f8101d6123c06c81eb06ce37a2065c6770bbe015c15d848b01b60bfc270842b215e0dcc6ff8e07019638321b9d15d22663e747a6866b0d0a338c1c18ab285ff38ac93b8f9481b7122c385909d0efe036c270842a857738947e48f8f1f9e1384899815d89323b72070c009088610fc150804304360d8c0708e251f923eb40ae84e122ba4bd43858405081a1dfc2608fbf0d264b3413640e186c60024221843f0542086c021805d0d26078c91b826d2392434c05d80c32112055c97a8405081a497423080e901c23eec7ab8f371f02123c06c82b983d637a2070c0e1028204f427081eb1f29038624580570e1642743bf80db09c2130479e8f5f01963e2206dc0571eda3d047ca80cb81b20aea004c2a10436061417f83d506e60584004869323921532004c00901e603a401482ff06e6077c1ea8363088610fc150821b0086017409e909d0e4603847d98eab0b4e2cc406581b31b9e425406d9145013e200c206824e81c303a40ef80d701e60a8410d848b0d2648dc74f82b880130f5407083d500860a84844805d043621cc17f837303be0614221843f0d260dbc258923704da434c17c925d005a44d412783e905a211ec08b81310a9a12f400483e3096d00267dd8f371f4e002475544bd897a3d5a1b9c3d505fe0f841b9836f1cdd053e0bd80f1029d0f5617f82a1088610fc10d8b2d20d609ac836839705f20c7c2638e8f1d0a39dc73783d51cc2395424780d70cd6016c0f0807f1ffd131e2638f5707c63e02263c4b707c612f67b3800f1ed912de7c7800f1f290bfe150818505fe41ac8368f8c85ff0a840c2821b0d26078c8e48f8c83170a84021810784f64224070c0bb0d261e92029c4b700a502c677a83e11f39014e7ce805307c23bd2029d0dd06a60e641508043246601e407080b1030a3dd47478157031638bc97782ff06ce07ac7ea80eb24ee3fbc3818f450dfe01fc0838fa3081a10fc8598fcf1f76376c0668052896f0a8410d906d0d264722258c6932461033e14880ce895b0824073449b93960e1c5fb44979996344c67185011981079e13082a683cb3d942728f5283bb07740f281df03d63a520eec49703ba079c71d44979c6638c224ac16502b6350a0b7cddf02de3522249c3b7046e0d820dcc3e1077e0f7c0dc8dee8907140c4cc44738bde434a128cae107220942034c48901ae01a48744083810611cc506444f97ba15fc5dd43dd87ba27842fc89da87bb17ec3038a3087ab3a2c2d38e8487873f446ec8b4916aa28940448c7c85f70bec77383798b422d22182c3691cdd0bee2d18b4885db2d6c3148b6c85bf3f2c3348f6285a70eb41eb428980fe0bec3bc428185120a02160c6cb0ace19ec24080df0507120487d847c847308e4641863316b508e6318862f165508966248c8c842718c4317837882ff1a9c352853712da09942da40fda1de30ba02cc623197900c61c483b7076600c41c0869516e100c607e803105a60edc34c80590d4e0e0434a8b7b16f207ec82f871d0f2e05fc62e916d1bee2dcc3178b7c82ff143482440fd87760edc34a931880b31a5402c40c997da475c92f40b78e4e089202cc0b700620b4c1db83bb071201641c08b7b16ea2de44f6850d03f612dc0cd817f0d1a2e1a05bc6a701f237e205accbb0c4a31a202cc6a701f202d402c83b3076e491205ac3b707660e241dd89ef01fa0e0405a80f924b22332046c577019100c616983bb076e00c4343808d016e08e41c080f924960f0435286a709fe0ddc5e789fd176a084c0804239811a02dc35286a7006213fc346868705a60eec1db828306ee2fe45e789fd0336424c3af87610e3e204c11c849710650a0e1c0808c816f02341d98687076e120a046c3b70d2a0ecc1dd82d300621a1c046868d05060f1405b857305820e245028c1f03360b7c1ea42c196f203244f640b7878a1a9435384ff0d1a0f5c2dc81f1058203e492582ed016e040c62e42ed96f227b45c2819b035e3aa2160c3c505da2de44f6819b20be1c647f287570d6247b430b82c085db0b8c05b819b07ba417a16fc76110261aca159c3c102010a6e1ba83d9062633ca11ccbcf20be27f2113c621015d084e2b985b480330064010805d10a5080e3d48c648203066c25b886f1c1d03260cd821280631a5401840b596e227fc0818bfa80630b4c1dd83b707661a1c1718031016a066c64e40b7a62227b205ac483011b2dc41c48c00810711cc89840318062148c1d9915105a60eec0d78ea701060ba425640838062148c1d9915105a60eec0d78ea701063a7416f84ac810700c429183b305a60eec0d791511d4e020c6d482ed0959020e01885230766454416983bb035e3a9c18282b31d36) (ReplayFast.packedGroup 6 0x1aa402d80a709661e2c3c490af0f060354040801301b20f7c72c40d987de0e7c47f846f1b3d03560a081eb09c23e0c7bd8f2d0c36094202dc13d00b5021e10d82a1239248dc02192c308f6092a02dc1e10102016c0ac8e7881030564740405b80b6020494c83ef0102398c6cc85e1026902160f087030e161e0c3c89345096603346de8db71b861fd46dd406f8436017400482a1000a4af434490d303c619dc68c925d239209b406192370822103415d82f900f2110c21f808701aa032c0ee83af01d21a541b181570216042412e839923321a3c100813d0b361c0c387806f05be0de4270865703460212037cd1906de01bc0f240d58d2a1a2433b8443087e0f543478201092e26aa043c0f3032100163498004810b3ab47c2819d1e7101be14c8ae707123f8a007c5030a1a2aaa002c21b00ba003c439868b0d0a0012007c2a10086003c89a821b0391001610d82a104d60c7c00780d9165a41b4021913508f6093c03c805d0d2241ac2ef8009010e01bc01683e9000901be03c810b0195001683582a120da086c021824f165a44d423d826b063e19dc061807900e60024221843f00ba00b4201840101aa045c04f81ab1b4201ec10083a70b3601bc22f800501b636fc7b28f5b1d423d4c0428f2681b70f8c13b40d5a0d60a84836821b04d60c7c33b82f901862cb403c81570012110c21f80f50402166c2ad806f08be001406a8e030cd2389a06ac0e101d60f8c06a406f892e327c7de8eb10a8201ba043c04305a219dc21f844300ba1a4417c80c30bbe072401683e90806021a06cc2a100860614856408783c2055c1ea8087092e167c2de82010b3a06ac29f81b301b2036c71c8ebd04f63afa06dc0d709661e2c3c690af0e4a109c59881df1cb103660f080d9268a1e2c3c4878f0f1a42bc3c187490e4a109c19580db1d9a004c0ef8b3081b7036c21041c98086093c1db805d005223f2009ce711cca39443fa8e66801f10fc03c844304360a8402e869104d60c7c17c80c320da41ac59685df02ae002402185cb081a497415d80e90d160bfc0f0800f0026199c043818501ee067c03f8e5d1e923ca46e081eb06ce03346f4407f87be3dfc03f8f86816b39f473a807f87de0a64114403d80fe020479d401383c23e5c7468f431f6a3f147b781eb00ae01fc01e80d90db9003e21f82bb03c21a2c3428411081a10142e5867708861a442ef800f002602b48cc81c90b3e0a2405a8f611e9e07cc6e140b58cde4d143c587d10c16140c05a42898cce1a6c61d81cb86fa2b9a0e4c1e10cee166c24b866f0cce3d8472f8a011eb202043bb40ad82120c7407b859d135a125c22f81c903964502009c68b0cee1a442ef80ad063a16744d68497002619bc33385a11ee5004e0098ccc815b078433b9199015a19bc3338f611e9e28040f9cf591cc602041f781eb026902b634d8ce2801f10fc15d81e10d161a14208840d080a172c33b86910bbe07c400785a7092e16f42ce831d03e602b20f0c48b03c107ce06b84b30f161e1c3e8860b0a0622e450b88b703e61f1a0f0c48f09123ea2056cab306fa305a043c0871dde3b8c7688ec31dbe38fc2478081007a036402d9348810f078424780ad1cfa39ac73a8081007a016c04340ad891e035c02b81df015a3d547d28f352452186c15f40ad83be015c06b83731e923e1c79880ad05110dce02b83f306e63cea1f9c1df00ae035c03f935326fe37cc8578791007a12cc7e0859f0b35078606b8f971d1a3d0c7da8fc503c2015c03f848b0e750f5622f866f0cce003c7b742ff80f2032c08582fe819703d407b400f8cde199c731800f1eb101e600484430542086c021805d00f23c740bd80cb07060f54835826b257a030c18f8677215a104415d869113561a2c100859b092e156c22f869b07c23b144f88170840316f4100859c87ab4bd40a3925c87071a1434492bc84ef0f9476741438722242207ac2a1001203d40658de1087e385c2218e2109c2050c10d869320d609ac8368e03063e382434886771c4e19a41b38c1682870a8410d8043257a09b48e490d306c602ec7048e27211207ac2f0849902ae3b740a140f58542010c083821b00120a840218277049e103407a80cb088610fc0ab80730322067c17f83630d121a4c0f1923704da434c17980c30cee0aec1dd868f041e167c1cc83d51f963cfc1c18fbc87ab0de4270915d0e161e9c8a443999ca63a1c73d83838c361a7a1bcc1591f5d0dbe6238cd919ca337c31e8f9085ff0a8495e86850fad09ee2708c4684ef46b407ac18b043601740048399081a28d486e84050196110c150807321ae03d40c882770d12414410786a50d4e10b41d881af0b6a162c3498fef06de434c0ae829904d21a6c7c58f3f1baa0b5451f426995ce0c9c525415d9ec63da40acc69b050103d603990d704360e6420682a104d60c7c33b839c81c3396c7b18f531ed20564270815c81ab39a47a38f7d1f223cbc7c581df01aa126403f84e12135036e3028607090d00167398e531cb639a4743805b11fe01fc0f08499215e0012065c2a10436010c02e80e08013032c00480db1d09038607a925d04d1036e150804300f23b9c78e83e11f1d002607080db05fe032c00484430542010c10d805d0cee09ec349923704da02ec84492f50d12104492e8695028e3a2c73f8e611d1e395430d866b1a62)) (q (ReplayFast.packedGroup 6 0x47c1af41d98176083a0e4c0bd041505560aa819281830eec06041b38ada14b481b40df84220d8203ec0df0145005e00b807c823b005c08e417f802e05fa0d8c017040506be00b82648347005c625419d802e21ca0c5c017075105ae00b88fc82c7005c327415d802e4b520acc0170719052e00b91de8293005c8dc4141802e2d1a09ac01724b904b600b92428243005c88e4109802e4032083c017100503d600b8ff4818b005c062402d802e00b2075c4b50a06322a066c11711b903262ba80c88183026c17a40bf876e0d6a05cc0f306b902c61c480ae8157005c578408b838a082a01bc03705ae085c04586ef0579024e00b81212351018e00b809b05ea008419783370ade07640628f4b093e116c031910111ce025a031c027058a06c2030c34d0fd5017e2af84d680430eec010405d8cfa1752010c09b05ed00661e38252802f02c400c838107220e2400b886d109a008441d8b4524ce08fc42f86311121008600b8019070202c41c4886d00c622241c8884d00c2017c02e81b30042227478d84ff0a6e149c802888b031a12d407c84c50f321ffc34e82ad047e224431185f90d1623ca031c531023e2c9a010c0190702005c4448f1b0366005c00c83810162017c02e85370a4e20b4802888b03f6063407c8462802f00641c880b100c2017c1ba83bf0d2a3c6c2988537105a005c3479051219e4bbc80a80f9004220fc41e8843109100860fd80cd01264b8411f8063004218c4435402184a60082049c84f1086216a031c8f104a622ba010c8610c6222ba00cc0b1012603d44828021002e14dc00c90650c56229a010c0930162018c02e80ab00424bb446540ab812603d448280c1017e02e4030805f00ba21641a1837d0652226c1ba868f0d26241c47c91590155008604980f5120a02c401084ff0a6214dc45d882d096a03ac08484930c5a21a2075c06100ba0c8c19382a7046e21a2010c09301ea2414058806100be0174593819501f2047c0f888bb096a0084075926f07ce21a41918237054d03d605880f50126018402e810710b2058c6ae9241048a23b43118900820f018402e92e5020e0ab2084c0930162008407c8117098a37743cd876d07cd03d6031805d002e14dc22540b1812602c407a8393071e0e1c42c888325c22304083c869047e18c447640f5812602c441a83910712206441092e11182207411f8631105d03ae031805d0ed61e5446c84c88043018402f83bf06ea226c1e383c1120e228497783b1257203e408b8199108e1a344658021105a273498040218042052200cc05f00ba00640ca40e98d964b4200cc2050031033642892e1047e218c31888c2816302c41c08393104902c644d837f1069024e3448092815b0da478340ab8c7635ac78640938d06400c343882d02d621d4049837f106d024e34380930172017c02e853b239a095a049d003002d021e1b383651c9902162b285b481030c14789407f8b8e0d2203dc5031e4501e61d8814480d315948584057a1a20bba029ca53089e2f1a01cc0890001002623a803907d6052c3b883fe800b02b40c58009054206140428057000a086c1c1807f03c64af413691c921a6021c06182f918d6047c08581170d2a06ac3478079088a2c8c100859b00a642548cc824508d2346403480e916920bec24b80cd1f9901a67e78fc71dea3f5c2d2806880a702b40c582a100fe4af4042821b000a4724635810b010e045c0d5869500121114591868f030a434c91b807900ba010c01683e9023e078c1c1807b0162014c05580810502057434d848f0cce3d747948f51016a4a82029c2a1010a02b40c2800903160e0c03f821b03c64724869826d000a4af4635811f022e1a54085808703561a3c03c9237088a2c8c061820100f602c423f859b00a615341e1849701261684074c9f3053d02c609981dd00ae0b441228d190162153414080e91e9a0f8476340e987220d3a055c0ab07ca3bbc34d829904d102ae7a783e11d91020614080ab0cd2020428189aa81b718a406d40e18336287206dc62f191d03661c08a3c815702ac14a828d064a446206ac7030ee60ffa066c0931ee63bcc1f18f9a81970c941948b6c816b033406b8db2815733941948ab680db02ac03640a7814e0e041be8ab4814f29bc1c88c18810b00140c5808502f60a8410d80a6810b062c150821b00f201fc0f192bd2392434c34480ad030a062434780851c8a0f947314085810a0a0434d89aa815b0a8410d8005014f010c2eb92f4810b390c73783e31cc1020665a8cc10c022a8a03fc005001217cc2224009854200140c58043001101e60c580050542010c03c80098312002203cc18b000a0a8410d804300ba111497b8677246231ac2eb8433025901be1f083e51cad016e02d8c2f072229d202dc381007b0df456a401380260df41c88a04802727441c089e08013175c85640058542010c0838009088610fc1508043043601740ab8079000a078c95e923704da4724869867706c61a2406182f91a320aec202840d0822497434a80e900de061434780cb01ee07840cf80870026199c3378a011e56398c7a780cd0571004e0f080e90cee34642e58157002600f402d807f03d60f7c84b80cd1b8101fe0f08f971e923dfc2f0807e80b73a3473a8e5d0bc202d2009c1e103e203a433b8157092e02b42cf81af0a7e157404285550b66) (ReplayFast.packedGroup 6 0x2842144c625015d057e09e807b0d2a0a2434d811920a205ec0af857907122e2c2988077078a065c0f8880685131a6c34a817b027a01ec0af8579071209dc1f68b8b039b0f14403415f82f60e2413b8bbc827b01ec09e817b07122f4c9708b4d0c4e340209ec07b027a270409e807b060a01ec0e686951fd604f414a828902be484214ac2890af212d417f829524220ee464587c3101a0c0c0b3898485ff07ec1c98253078a261209ec07b0d2a0bfc09e8cb3062e41447cf431782f601ec03b8cd7145e0e245f392ef07624b8410580eb01f21c749808199108904f617f807b0d2a3fac09e8c95062e414466143178af2284c0fd925f100e1f041c483bf0e362ebc95c92ef03320c5a09ec17b00f604f48288389177a01dc25a8133077e273c8f7819906662f2209ec157039a01ec1b18389069a15e40af89f707da497c12987c10f861efc1e587950f423f9409e434d82f601ec5de92e106d5057e25a857925de0ec407c80eb116620343c993130f3a057a17fc17b00f61a547f582ff07122f9c9708b5d0c4e348a17fc07b0d2a0e241a68bfd175e3254828857905fe284a1a6c17b00f60d348288b8b177a0f1403b81338af212d453888430266201a1a6c07b069a05ec970807b06ce0f1403b836b10863fc4129813381f204cc369436b9676189c668436782f64b8403d8b130c4e314a1a6cb8b177a0fb41b5432f8c3e0a0a193d2e100450c161c9899283ff26bc286899283e705ec1c4839312be4b844a48627137507360ff807b0d2607346289309209607ca0ffc07b0d2607346288d1d19fe32ac1c48bdf25de03e498490510d2a289c1938cce839b01ec3498d1d19fe0e4c1e289b9060a1a6c0f99051023e289c1ae81fb0d4e201c0ff81cc860b01ec3498d1d19fe0e4c4dc83c519560e245ef9051144e07ec1298695199d01ee03d85f902f61a4c1c487b325c20a861c98631129501ee2fc869300f61a541508cdd1a160c1465c904b065d0c1628385f90d2605ec25a838917de405497783b125c2414464580f914661c74980819920590a8634d869302f617e415083048687102c8f4430587120c12150c07b0d2a0a84825831d8712188c05742a18bf205ec34982a1063a18c41c48b3524d22ec218ec579063a1e4c3ca8fe516050a860bd85f90d260e24150432ba34a2d5a03dc07b06550cbe1c48bee865717e4349817b07122fbc970863116c901ee34d83890d2a17e4349807b20a22f545c68bbf02ce202c3ca831d1c922ec218ec5cd1e4501ee2fc817b0d2601ec182cbd525c218c45a7407b8bf205ec349807b04ee2e345df89f9078a15e417fc1fb100d09de298811f04ee100c26a407b8bf205ec34982a100f627e4970863113cd01ee2bc85f903f6497c40387c10b9a0f143ca807b18850a865df92e10c622cf20bdc68f0d260d9c19783910d361a4c1b3820102f62b3c0bf83050d960c741bc835d20961a5407c8a9d065642ac3c982a115720bee2ae86a882f71a4c0bd832f0d260dbc0bdc17b07221a4c17f82fb060a1a4c18e837920964bbc8288695153a03e44ec832b064f07ec23142ff8d260c145cc85f90d26181c18e837920964bbc8288695153e03e41a6846305fd0c76349831d065e1a4c1b7831d87221a4c10083270a6e07841a1831d0c4a2b42193c69306e61a4c193830502f70d9c1c8817b0402193456882010d8619ec313812114890d9e349834f8bf2181c3118ad88653048433d432787220c9c0bd863515020f1435888110f8a1a4c17d869b06f241444ec925f0d2a0d9a193c17b0c6a1a4c2fc860715060f1435888110f8a1a4c5cc86990d360de482883dd24be1a541a7417b8402152c3498373040245fc100867723c61a4c182837902f60d741df80f9023e1a54194832b05f6210c193417b8d260de41ad835d0d2a48c41ba817b02fa11342259155085e080c8f9437986f207cc30092c486f317e430391c686e70cbc1b7c5f90c0e0e4c497432f87260cba1b3c34f05f615e4195434f973215e417f424d8056007c126409f813e0bda1a6c69903f60f721a4c6250d3d0d0e2fc86070c5e2a42193ccab0c022a72182c305064d0bee17d8ac2865f24b430089b886572ab43008cce865317e43038b99060a0bfc4218a9e864f2b5c3008d1c863b31fc3008a8e860b17e43038ade85ff1a642fc8cda85f7180467f42f9a046112217ac1fb13a90b7e311869e85af4c5c405413da62642ac25a8f230976139c274813d20324baa00ac015057a181c15fcfb919410af654c85071535005666485030a1a005215dd14508910a7e2258cf921110496092829e8127024c47a41e18d960a8c0d781e08573192421a85f4840308042fc86030d261a6468c8389214a4b843188b60854f2c8c22442a18afe3f943ce86af0bc20e9213bc077041604e413b802d0216494a14fc11300590a561c98916851b142c281899285130e4c4d0426583f203b2130c38917790806132820104c20a2213bc077027209da144c38925c509ee0788dec84cb09941c88ad284ef082c0a3802c84cb0e245f18261a5c2045212ec38917c509461e288a48453128c062420b84c208b415640c98336032209cc23d0271080e1db91ad020f041c1ad42018c12188456841f387122f7a0f5d02d03cb4bbc0f1c0f3025102361e6808c83c31b2c2b385be83bf15d425c903a83bb)))) (q (q (q (ReplayFast.packedGroup 6 0x7a605283350cee19247728378813f0114052809f03d24a4c57941e9808a0294018809f04f6030c32482b90cee478c13592c703d1027e0528031066a3b9404f867700ee1924972837885570cd41db82c1188100c605280311dca02940188335055619dc63786a50606310411b80df202a43fa02bc05705510c0e155836685833f7c11b82c0813f029419a8367076e08dc04f836083eb01140fa42af808a33d431788bc855700c403b80a5008a4b940facb9f19e903ae02b82aa814f0cd417b82f30456235a018c0a500624a4c19f4031806231e413d403187c60114052803115e606c41db830280630294018812125ad00c601880a5067e0edc022834f0c6a3dac15780450d32016c0539313101a03ac31181f4869f048433b401587060054157c0450d32016c303838114e500561d48015008a1a6402d80a72186202c2e686230f2a3c8c0fa403187c60cfc0528031055e06c4181c24502160d82157c69104f507fe121811b11cd041e08392ee83e7223c15740a583fe0c1c36181f307c6029402280e5a0a22bca052c0a5008a0e041c9897b0c4e24ea052c1ff060e1b0c0f983dd014a011457983ff25dd02960ff86c3060e07cc022839f07ba07fc3619039060e44ac34c801315e60d3c34683ff06be092411a80a5068600a421d830300e619ec072818d232a1b442f281b59bca06d43f68e9087ff042c2ec83f3846a0d0a181c6c30606058c33a43038d86438419d42f9885e12a20f7c47f05f207ba15fccc9057d09ee022830283ff0f7413d81ff0bb208d41a18029029107fe0ff80450fb647720ffd12b07b902ce05985f903fd0be618682f887df01141c0839312f10de6022837884ef45b42b5840b04ee44ea181c69906050de667a85f907020e245bf434f87220de2181c34f00b50bfe11a902d03520d0a13dc2ff07de09ec65f82ff873e0fbc1ee815d262a103401482ff06050fbe022838107220fba17fc04905fd07fe91e81fe87df29e43138a3c87db392435a4093a30608b404943eba0a20f8a1b6c36d0be90fa61fd87ee87c7011486d439f873e0f742ec823f18f201147b583dd073e176411a834318f201141f183b1075a03cc97743e387ba479489585d707ee1a6c1cf85d9047e011434c8691014e0fac40583e30c6a0fa435843eb8f2a3c8c59b43e9872229a21f1c045073e0f742ec823f0bae101420a82350ce61a940b590da87bb01141eac381079b0f34584862316150f36313863118550f0e210863116090ebe08f8e468753011421083af0c0e0ea41e08a7e875f0114534860708410e0e022838107050ea6544860718b10e964f2874c873f4be4895833287332d04599862719590e361c48aec870729fc3038c3086f30e0453b4373847e2d121b7c80f06b90d9e02286b4868f0e041c98976867f011457943178c9210e42fa42c19a820aaa15ec4070bad0a263108a48808b1a3c0224111882202e603b811080f718cc5d1404580f602e44558389044e0af4022807b01720e2420688ab05110af603d80b924da3fdc1c480af008a189c57f42b7a5c20e72144c2891745090636d8241005902e6022807b017244ac949839c856b061c2da413d86ba1a9c26b41118a62113205cc0450d260444022869300f602e42068741027a2b82150c2c1089104f62fe8ad882231824300838917d5003e00782bc8173175c03d404580f602e4749813d0362006c01482a1008a080c1228111076e45ba150c0b9027a2aec34c8b67017201ec2a5813d036200a434986950f9e14dc22283f7028e2aec96b86cb067e3a4c34c869b081e0d1c1ba83bf054104f603d80b90d9643842a592d7062e1b6c0ae8029056e04f415a823f01260d6c87286a7094e07242dd42b580f602e418b92d70d96438415b854b0d96439425082b506650d8e2c690e4856f0ce415b80c4869b147c62643178172152c36590e125ae0cec34991a4860b049408842a19a061e5446f40b980f602e4772807b017244ac13dc8ab066508068f990e4817301ec8f2807b060a0d3411a83430052052403d8305069a08d41a1824504020ec405c902c84030c1403d834d048a092434c912b014a1a4c150820d0d2a14f411a834300520c5c1b1827b0402480c83386770f9e0a7a13dcb2504f50d8e1c989090c0224621a6c5d900f50a8682885d9049208d42eb8405026a05ac0a3810b07620a821a1c1350bad0cce1c48614813309b48698098862f02cc3008333062e144c49343338a1a3c02150cdf5054207645ca43179946180454d430580f644ac34c834908510c0e23f81ef090a12844fa42ff813a42e46da42c1964611fa150c26d000a07640c642018bb208341ba9231135507862bc925e82f702f4107407b8d1e01ea09ec695052901ee09e820100f605ec55d8cbe827b080403d81e1224604f490886cb1bf5078609e820100f605ec55d86930d2a0a5410381e0851b0a348228c9483c30e4c982413d840201ec0bd8abb0d26078409e82958d9614dc52c91e9234645520f0c17b040201ec55d851f03c2084a103c6cb0a96081c16042779646107203dc20100f605ec0afc6c302bd07ce0d1867a82bf45fc33d864d034504f62fc82a080f701ec0af8cf700f6057c09e817b04ee34320afc07b02be270403d815f027a05ec13b8f9e82bf057c03d81f282bf05ec0af813d00f6412c1c485310686) (ReplayFast.packedGroup 6 0x46bc9538082835b083407383d7019a05dc1834171859e0bb2041c0831b4a0c0a041c20d0372020a092c62b0c52320a080c3931879039e1ad822d00620d6c116817106ba044c073812508064aa40d640e786b605c4116823706ba04041ad8171045a0d7408980e7080610c4222417186ba0d6c11b823f099e13340b89095090a32fa0b8c519099e0d6c297822d024a074c2244101822605441eb820d024a100c95484d10b2e1a8c3508063067e30f40b881011da63e4c2848af886cf018c11141018b2e33340b881011cd9078e97781e307590d86187814c869f3e1c798861b1f2d05de0318c3c82d305a473581651ad905a60b481771a910d161eb820d000606dc6d2862712350cfe031894f0c4e271a12dc25b1b8e0cfa12dcc3f1812096c63a433f9d4a3712196ce6902c23b3a183c30702e605846a443079c7605946a8430587de08e20d6c1ad07590c0e1c9837f14090c0675e866f1d9d0bde73781611da903960728cb085cb42d406242cf8c5a18c469241d388661a5a0b8c1d302e20e842ba8ce6836f24ec485893d128e25140468950816b3c7c13f8f6c806f353c6b68d751a76358c6ac8d53016a06dc01b42c5945a33c462b904719610b0623584711c210aee31182ab8c422b4a054c0a91f410886110827f050a359a110cd5f052e3c220eac1d506d20d9473541d5918e3c3a0c7c029003e04a209dd16f06c1047616e87c88233202416d4051809e01441b04101936a04ec61340e5945a315c617810119e103361ad835d009a4022053c11d06c1026e8c3886680c70e040ea806301360b3c1c882a914f1026e1c083cd07020754167839125c229e2031c38103aa018c1678391115629e2031c1d507020b1202ec38103aa029c04d838100c6017405382cf019a0f32031c1d50702029c072805d059e018c0c740e583aa0e0402e80a7001a305408c8c0d11b603e4155405d87020754053805d013747741c8837314f101761c081d500ba4adc61a4063a4ce0e4453c405d83aa0e040728c05225607541c080e5180a309405382bb209e3034286800d18560b3c08b869d0ff21f2c160809b25a6018c3ae83f704420172072c38103aa029c3178c2b059e0dcc07242cf83aa477215dc1d5070230541c081d5014e0aec60683450cca0b16615862f18090aee1c081d5001a3094283869d0ff21e5479183f705764b4c160cb0b0c6244ac61542bb870207546128507001a1a743fc87951e460fdc602862f18561774058838103aa30143178c2b048a18cc5854119a09e04620eac1d505764a4c1c083910c4e22ac51e42bb87020f340ea86990c464b8402d41d587021a6415d862703aa0e3215dc62319e90ae665f80790229075677287d6831f148c1028569022e0ee48fe919f03aa28d40c782b920ea239c02480a10176410c86442b98a4616244d642558b8a18f412a40cd840a033204ac0951752141c5d641b3858a1ec208cc1190d4a06ca155c569040a14dc0c888fb09ba075208cc569040a04642968a3881d31574074426b95a218a457040a7814e436a0a5d2d302963d2a053c381259e0e0405386b505560aa41ea80a78d6a4a4c05386b5018209aa157c6c325a10aae3138625160d0aa611f931484f70c44139423b88121ea418240638776018a067c033019d08ae2b59254829305248c141f588a603c631480f083d3085431181e59392245c0fe8a1e823b013c8b740c1a5c20472053c0a70c5218843a840218182008419682ce8283013c20f411d91561a4c1ea4031806247c2073c12502820d82018c403024a34f2006c00d01ce1824018838101ce011430180f18c4230aa018d12b0bb200c411d839c81cf0034022838108a60034022869901ce0a3a075c6a505dd027e29b809e81cf011400688ab1fb1029e1c08452814b120c64c85111349027e20691e8812b14342818bba806318844144015832e03c40ca400d802a00c40918045001a005404a80a500620edc36187290556027a04ac045014a00540068031013e0cd462082ab227619dc51186ec80af41948b6856b081644ec298848516460aea006c0a5002a003402b83b706b608c412183e302d6100c46a4057867e003605292e1001a005402290650a621ad2006c0a5066a00549358677001a029c02b823701d6048c8cc4057814a49ac19a800d0cf61a8c00a8045012a015a006c015001a2234022801507da0036052926b066a00540f482371882003493282f7058a00b48cc84330806112204ac22b0d6a14c4269853106020472047d0492156331a00ac031002a0fac052808f0062024619a823718824344154408f806200541f580a524d200c619f80a51dca07d200ac0a5008a00c405d80bd066e0ca421686770d461b0c1ed80150122025417b82f3090a120410e90ff0802062c2334015806202f405d80a506521b0c19b86770cba1a4401880a5066e4b5c05e832901761b0c33b865d055e0ae4949804507b610b434c8015011e4b0c95c901505ca039c03981e481cf09ec073853d030e4bba047c243011e0bda15cc33f055f00c40528337085a4b7c0f4427b88961134219841e83d3029477282ae806302940f482c10062027e949827a8063029401881e905824a4c1db809f008a030c18383db0572051459692c30d220052160c33f03d3011401880a5066a19dc32481e904d70cd4620823710ed)) (q (ReplayFast.packedGroup 6 0x66c340876108ed04fe09d81df055e157c1db813f0d861ca4031823b001205440dc920b022906e654381b915a9077e031813b047603920adc009257a0d6a053c34b014e016a09cc13918f5029e1be8add156a2a940ad80a7152d072e8628cb0807b077c09d9293007a30bc3148c3a807b002401e86290395077e004813b2526077a0b3c1671831077e02d86291fb1074e949813a837329f455f8add156a27842e081de82a3054456541b795aa0df461741ad99c2343c2808cbc83470e043178a6a822b018c08a418f952e18cc525416f82de144c283892882df2aac285892a827700240b78063027632341be8631161d05be895816e8193032460f416f80c61c820b3c501184d056e0078acb156a1404552415186fa309a09dc06315c6189c52541398a0231c2080cabf15962ad42ba8100822b0df461b4101957e2a944f08a7d05662a1a052c0a5165618ac5b640158012437c86d8009802a1a2400a86830011039e186818a81cb210476d4015a5c206b400a82a9044902ae6788cd5015615d468240ab81560392066c689047103066698d28816f335465888b31a0902ae62b83c1185d029e2e084b507d10296319862d191d005697088ab0182005434a8062802b018c00a83b1202a08b4977902d01e608f401681150d1e32fc03c8db90096158422e832f0aa900560318695197e029408a8cbf00c61a640558015052a029a00ac4ff00da414409c807723d2082c164840102f6005480940ab822a32fc05586cb25ae152c19c81631bf6081a055ccbf016e018c02286990a7a02ac10681e91dd902ae47a83b9021e02ac20084451646387205bc115052a018c8288139197e011408a80b706561a7404e87f90fee1e547f28399019a039c1fb8f2306d5039e03b81ef08fe12741e840cd8c4618c45a88b6b167e059c58a40b78d1e018a056c11f06dd029e4cb862305190296091827681370ad41bd40758c520292027c0050325012e8f08844804346bc1d640099156008400480e702fe008400483b9076e033403a400981ce00841db83b90d4e1a9400491f7009619ec8f18339050612840d1404b81ce00841db83b9009e012c00483b10d4e026c89c80a720061a1c39e820d02a2110c458835f045a06741d381ab0689029e01083b700e9026e09d80e70746008435380091bf21a5a027c0090276039c010835f0d4a478c36084a521c9002601083590bb200841dc8009009e0edc35280e706b24c2c09d86a70136063c108841f014e19ec14183c923c5026e01083b90012013c1db86a501ce4c2c04e80ad02760ec41eb86a7099e102c04d820d02020c1476a8dcd1f2a3e3c0ba85a71312245202ec0b70dc500260108359076e1774004900300e9002601083b902b608441ac80e701f204ec1d883b7014e4a9c05390950d4a08342ee83d70d4e05bc343873d088243842428273058e0f0c0e9805d041a0cb4109820d03ca3b2c6d78eb51d9a1794004416fa12a0f5c080820d0d4e1a948708485058e0c140e9415b80420d6407385dd076e0e8c03a413b80421a141db88ab00e9026e96b85290135039e01083b711560452056c6a50d4214bc34283b906b2084422180a6805700ac0b681611bbd00ae6f8815b1c7500860158021028a0d6c11b813a8043008480a823f00564b8415c409380de0f9405640719c760da475a402180e200840494091892a05ba015c02b064e01c202ec1b7016500ae038809300420244010805d0372406c015405d880a3fda015c07100ba039a010c2b700e200ac01082bd0229008611b802083a70bdc79981d31dfe24fa092c12501b634920e9cdcd1f1e11d47bc41b9835a01c40dc899d00e206b4049805d005643fc0dc8c410552039e62480e6837301c432986850d9a37ea0d6c8ab25c232fa09dc23f197d0406080800281bf344c3168b52810738dc34e4071a5c201c406f88d10105039e0318c8c81bf01c404180cd80ee1a1429d868723ce05ec16440a7856209ec156408386b608fc03ac063044901c6073808300ea400c97091d500e2018c0d6407186ce01d40738071047e039c03a836700e20f5c06681b900c630f405380630d9613fc62483a505f607dc16240cd81ce01d41b3807107ae147c0668063187a029e0b482a525ad01c606f80a7027601c422482ad23a6152a0dcc30f02a101d6073835b046e08f40f58074836f18c44c540b38166254203ac35b047e06e411b8075047a08b416681150d0a0cac04e800307ae083465f81e9241236bc75d856105b206da0dcc35b047a08dc07381eb00ea0d6c1ae823707ae1a1c11f820d149a06e41e18307054a4bc20dcc237047e04520d6c94f0c6226fa059c941128e210c4a1407580ea039c041c35b047a078a03ac35b046e0cfc03a835b046e0f5c11f80e7041a04040d682a506c20bdc04189ab110202cc313903e81070f5c041820d01ce0d6c11b823f020208f40d682a506c2425429e84430cee0cb41ae80f90252063c079806303a613b491181b883a7129c25081b98ab611fc12d8302835b0d84183407586b608dc19f835b07ae08340738075019a1a44033806d054a26aa03ac35b0106039c29e81ad00ea001418b864b0189020e1ad823d01ce078c1ad8237067e0d6c11b823f01ce06b415283d7041a020c08082f7037207941a383011a4906e61c9863105d9020e84a83d7041a) (ReplayFast.packedGroup 6 0xd6408d811f0156026c061843b025a159c2ae841f0b3a068a096c5cb028a107c0bf409b8b9602ac365812d0cba1f3c253809b0ace107c0d1c53720ae16f2096c5cb0156051436585cb083e14dc0bf86790aba04b419d417f8a6e1b2c0bf917d0b6905fe29b844482f3172c00b8689021a0054017813906ba003c0bf80aa826704e40178689021a005400b800f0b960d6c80a835f0d4a1a9c1db80ab034604cc4b68179053504ce133813283471a9c35281a30cf21974253809a834740f44b640ab9a3202aa099c6cb013102ae055833d026500be34a810d005e46b407c8689002a003c09c811f0c46065e69a8cbd19c20334687414b871e26320a1c143149500be34a8689021a052c828800f005e00540d192ef01f2065a0d1c63113d62d4c5b78b431672225458b402fa0a20054825811f0b9618c44f58b5316de2d0c58b83c503f615e440384ff005e08e20cbc63102cf2d4c5b78b43019a2ce20a5c689002e003c0a586311495052e3188143871e253a01ec9d715962bac01e8ab504a22a1a099c653026504e600b800f0d12188c4e3838f15c504ce1408f74822b18cc09f410d802e1a2416f40ed946e040c65e40db8a022a9a066c84307c2118a053c577156d01d60e382f2802f1a2400b405980ae18947094017802e0024007862300af47ec0574031929e0e1c5804017802e1a4c344800f0d2a0a5401840178d2a00d40af80350d12005c00780750d26016402b86231a1d015e03b8009014e0fdc1fd80cd239e321c09c8c711922170402b40cd98de1a8c23e8b2307a1029e19a86230cee06b431a8d3519c2023e16b931280eb003c3448c4880d31f04405920480af15e409985cd0ba60f840d9922a806b1a2400780318b96039200bc01700ae14b403b88e300d20824131822914b1005e0188035021a14c402b833524b6005c20191e880af068c007868901b500d60188e490a6201dc0c98197028e07640bd85d109aa100c209801702cd00c60b1800f0b960332007c031001e188c31880090722291a018c3891456003e34a831d006a003c1db835b046246b40268115028a015c18e8009028600c402280750c460e4436f81b71562491c4984035806a015e022831d235a1a5400480ec8063003c18e83b706b608c4018400f863a0edc1ad8231235a003c087808f009a052a007c31d001e011404780570d2a083434c806d0a7a188c10a8eec80af00243498056811f003c01ac31d0012023a007c31d076e0d6c01a82eb235a047c82880f90d320054004804504061a54053800f0ac211742404035863a46b408f905101f21a6400a8009008a080c34a80a7001e00d42b0845d0d9a29442aa40a7863a00242e58623014d06e686992310cf103b608f80f90c460e4407641b787222a8208ac10f0295023e317816e801f003c34e86230ff21ffc3ca87c5011e06dc08a8c96836f412485583911551023e0478391154d029e1c880a683671e543a787cb0baa0d5c1aa84bf0fd502561c48094834715ac205853109a1066e1538e1c83171b0c637418994060f8490a4163881602e2046cabd011a2a1209dc8db1539039e073813b0bb20e2450840c587260312073c0090bb20e441ad83b701cd04ee09d81630c5e00240b781dd06be03e4022818907222a2c46d8a8c83131a540b1416f87260e44492413b8c5e1a6470984290bb204ec92d8335071218c4577413b871204ea0b3c1e70059050e1c9814282c70e440d18699001218bc21e413b82762f8c3158b9c82a31a0c00a413f88523be209dc62f08ad03b655888db1541039e07680e6825b07e49594125871228a2090c38900f5045665281e11429003e1c8800e819304540644107882a10140ac407b820e01ec57f41158c5a18ac58341078c5618b45774101948618cc54540ed8c5e18c452040e7948a18cc54740cb8d96080496b40c5872224b200ac68f002902ae065826880970aec13540158d1a005201ec16f126a2ad42848aca802b03140258015007a04ec01a82430d6e062c20080e6802b031405582af027600f402583b1002a041c0768337255e04840b1854f0aa20be2076c31b015702ac0318124818b018c11280ab8276091401e804b07620bfa025c04b0012018c08a811721bd012e08a803d00960ec436187b10202405416e867a80971a2c0258009007a0ec408a87b1165a031468c810121e2018c80a839b05ba02ac6ae822b21be062407680b4809700f408a9293009503b60d686230395031601e83b10012005408081ff022a047c08581b3005a04fc1578571025a1ec4161853723c20eac35d80ed0b7a03140c2842f088d04b6361841907e247841d586b90d7619e42de84a9025904fe00a8115020200f41d88063036607fc085802d024a10140df404b87621ec40eb804a8277405401e4115a5de00f2080c03d202a0ec497787b1043a012a01ec03d20a2005207ed20b24c100f6346803c81932c343198c06807b1a2c01e40ab95aa188c57140a795a218bc549403d827e04ec031803d0d8605440538c11183230046138a0502ce02ac01a80c88157018c94980fc814f04ec09f803d0d8605440808063014e00d408a81d30c4602aa053c06300124a4c05392f318bd0406031800915c6040401a8625152d0546031800901d2073c0a881152526188c0db415180c62b8c56e8a7d150e278455f85c50696))) (q (q (ReplayFast.packedGroup 6 0xdb2016c5d900fe020c03785990fba00e40d282410146091c119802c8073176403f855100720cd412282e92412025201cc05f0bb201fc2a88097013e46540d58131010602941de8cc5241245e45ab82a5041e01a44588063007102963ee8009014747cc230409fa32a48c41ba40978bb201fc2a8808300de16643ee8a0f01ea025a04cc00f15e5017e2ec87dd08c2017c117823323e5017e3ee85d900fe154409b808300de16640168cb700bd025600787d680ff01fc3ee867308c21a8c24f855681132454489891f011e2442041c6cb249901fe2508c8480fb295c1bb8a6e80df1f74037407b801e01e600a87d680df118463384a10d7d0106020815700db003c185404183e2055c007817502da01bc8448041005601b4705406f82c2003c0ab80e300f201b4037407982ae003c0b0817502da39ac8a58e0a80db14940a94057801e2582022c00f00c500ee25a85790a024c4c04784cb1016203440887950f421f1445984e70b5600ec3f4842301a900f61ae83d7205e093a01ac08b075900c653491c08023198418992c2801f1a543498031001e41448c188f5021e0fcc02b400f8062002400792930d12004407c803500da00f402283f30226042c0b785d707ee01e4319887880f3020c03c403d80da00c4007803500221a24949800907e6042c0a1803d0c66052a03cc391020101b6895800e806b17640074011802200c40078689006900f63198a96806b4a4c00a80092256032c1ce401180621a2400a8011006a00f41af92ef0322064c0ec8005172900d6018800f0d120054008835f046a4bbc0048035007a01a66fa85d6807b00c4007801106be08d40a38342802300c41ae86a5001e0d7c124823525de1a2400a9293001201a429e806d007a01e404c80111aba47cc164407980da14f4106833d00f201ec1ba822120ce422203dd069135501e619e806d0a7a08341b889aa807b08344eb803d008a3bb2034c4110279003e0188009001e1a2400a806900fe01ec8d680f9012a01f41c880e9002a28b466a8cf1013e01e4044409f9a5203040708c5680fb2b54022807c812b003c04a83911a52335465880cd1a0902565568ac315ae033454e407b801e00c4004868900f602541c88224812b189c568407f80621a2400a80570012412c08f91ad257e003c03d807f072228b46948cd50182341419290c303f6253203fcaad1586276456b8ad5150215e40fd8507039901a6018868900ae00240078d1900d246b407c811f00fa0e44072406980621a24007800900d20e440b8407d955a04ec56a407b948a0e445ad4069948a18b456940578012003c34480c515aa0e3c4df403180621a2402b813f00621a241a4405780621a24007912b08aa10da029c12b00a612441604053931a01fc54b403583b206041368b9480631a54018807b157600c47728035001e01ec3448057008a014c01880df00d100d603d8031157600d47728030806b003c03d8689006200d4034c18b0a7100d63498689001e341466a83d31a36025403e8069006a11a407e4095801e1a240b1808999061894690407b80623b9403d407d857e140465840358f2a2f9447788eb196202dc28084b5006901ee344800f079e109202bc26119a9014e6868d0480631a54029803100ae0414319842880af003c018805322561152029c05300ae01ec29b8077052a36b4131833905c901ee018812100a6015c018800f013e02c2029c03100a61a640998031001e44ac908405387122bd2018c03100a501668f9859c80631a54349807b0062015c3658689052a05742a580290f9e016498a840d0d8100c6018805700f61a2404f80a480631a2408640019c2600c4228812b0922000203dc69500ae003c8018be516b6311434982950c5a3492000c0890002425403e9111056100e601c894e80af003c3448057012a115403d8104807326340958491014600e448e409580ae014e344800f00a610dc03dd12b0229015e34a805700f6003c686812502222d6404a9109008a1a743fc879502ba051c349801b00ee42ac79180f907ee44dc0c6927905420cca02fc41100bd01ee055815f00ae01ec02b800f01630974316905881571a540768057008a1a2408d815d00361a4c0558bc5137a141c03b8111028e1a7468a87f9096a1e5426284c301f20fdc89b818d24f20a8430a40ab80ae03b402291e5012a1a743fb87ff1fca1f1490280aa80f7046c13a807b262a0a24058411b8712015a076c0570d2a003c7cf804507122ef406fc5070af2062202bc05702be037a02bc6950d12003c02b8d0517b62d4c246807702221a4c07640df80ae1a2406f40578d2a1a2402b8b010c4e02ba02bc11b02be1a24096805700ee0444349813901db189c3908197081a066c076413996de059c5a18b6316d22ce41aa85790b8a227c25a8de680af00c43138056826718cc709412d8d12089208dc6890445043624d862d006104161c891aa81f71b6c20d82bd005902ae05886271345026e38087e880ff0e2c5d2405384b22c02017c579005d00d607d810506aa3c8c03f87ea805f16a442a9086802f234c1c38052801f1a54349810d027241440178689002a005c099800f235a0edc1188203006a1b2c074853704ca06e487086cb25ae439410c842f0f620f64225814f06e9003e099810d027200bc3448015002e003c2e5824d02f2) (ReplayFast.packedGroup 6 0x465491f401d804601e40058031000e0d4c0148f0f1da200f46e480550dce1d5400e81d5072900768ca801d0d0e45a201ed0b905ce3bf416880a9019d00de06882fd2106463473590771d4d00460038010806b045c1dc806d138a4b62011c0070052008c0c280351e1e0a1c7ca403580520f8475b82871dd9008e0148023050e0a146bb40239abe0a7478f401d800e01e40098c3d247d002e00392c3202a04749778007005201e40058f491e120d94184801d14fe26ac1e581852106359c72e81652102034c7b1401d800e00a49778221002306144d5400b800e00a403c800b018e4bbc1ef89ab07ca3c3c0c2908301ba09fc17e8d6d03aa39ac0b4876314fe248c0f684ad100e29ca005c00725724bbc1d8807900220f7c4d5818521064154107800b1ada39ac39a81ed1f2616cc17d4011800e00a41ef8f0e800f00a403c904307ae001c80a8011003a02d414c82871e11007603c801d00462ba43108ae4804701e47b5873d15d5007601e804b007a01e41eb8007076200d43308321003a414497787b10216412c821901500220134122808500c641bc13e818f0d0a008c0198036807b01e41eb8007076200d43308321208640540088676806b01e447b4033812e446200ec07920860f5c003901500224bbc02683b10f5e00a4844806d006a452c033822112461cf43428933126e4564497863b1e420da47464011876208640084007812a1cf400e807908da025401f800700660f6c1898685006e18ec013ca5f06ee29da003c095000e00fc014803d004d00fe03c87af0d0a456201ec38500f211b401e863b012a0df43428b7e807b380453240279e4209e401340339c02298a013cf05004e0c4c958401d80f20254821801d2321009e790827f1edd007603c83d7004e0ecc00387af03b60f6c1898b2f030a007417981c701ee06c200ec0790f5e001c0ed802707b60c4c00e83d700b60ecc0c280750079009e03c9043012a0f5c011d01f0046464200ec03f00860bc416d805d070a028a003c09500f20f5c014803306320c4c1108007149e009c00e804700361a1c0aa4047804e001c01983130632025403c83d700920ecc02d824f013a1f64023409d80660c4c024807907ae0ecc18c802705e6067c1d6405b87660bba024c07907ae00cc18c8313005208840038027149e410c125805d05b602741028022803b025400e80490496046402e404987660bcc0e881a1008f07643648fec804f00a401983130442293c9108094803b013402382f10161001e03c801d004e01240ab814d000e019c02d81268093025405588a92442009c019807900920252055c027005200cc189822100f20254490922100931a1c0aa80490d41016e1eb83b5038a0b4a024c6a50d920b4c0e281d8806f3dbc1f28eee806701e41ed4029805200cc342825e806700a405b8037165a01e4024805b06a64b0c0188efd237e02fc51e837f135600cc6b6818506bd016e0248029016e00dc596805b237e017407586a080b700dc03c80310156016a058c2db00b902ae0248029016e00dc5968ffb08f6017400e82db013a02ec052c68504e1017651d83771479016e014868504dd01260148685257900a601b8b2d00f21f5c03680a52586055c018805b0f46086c95e906b000a0c7c2ef8f491ada3e5c0688049076e090c0b5806315c600a4575834f0c7e06741fa8f771e323dfa024c079006e2cb43eb80a5258600c402d906b1e921e8c05d8f3101620b546e48049014244ac89a405b80f200dc59687d7014a4b0c018806d02ae23845a280c5002602ac6b68033219a0c44013835b076e3edc81e805b247d00ce0198f31042e3d248df805d222d02ae3eb8079006e2cb405292c3006202ac8df913d0163036452540ab8622038c05f833a806f2cb403c80ab0fae029496180b120d6433418880c5004e0a441ad83b71f6e0cec81e805b01c600da058cb2d00f202ac3eb80a5258602c4060828b053203140028d76818b01e40bb8efc81832cb403c87d7014a4b0c0bb8f4881632cb403c80ab0fae029496182971e920e4461e40ab816e02ac05840b78d0a4b02058c0b1016e0a4c1458f6c816f001477d82991e0502c66b382991aed02ae14b8291053a3db48358f02814b0f5c836901480f31a0c03c40a3801e0df4576407b8d0601ea04fc6870129025e31d863915b1021e0958129009a4052042c0f5025d016e8c19015035501461bb8a54803f003c02d40018d9619ec00f800100121b2c2da86a7010a0a8c959844b089a45dc1f880512526107a00fc00100121b2c2da86a7003e16da029c00900d9007e0c2835c800316dc000820900a6007c96b8331012d014e0008abb11a2025200fd17725ad000636585b50ad20a8c04380e7010a000496b86cb0b6a157415185b7010a15a4043809f088a3fe40e480e7256611348cc9089003e4044029409f8d9616d42b485b703924b5c04f92b3053e0fc48088094813f1b2c2da8569010a0a8c04380e700032aec8018000810f4b5c043809f204a112c25283f12022015a04fd00325ae4acc18a8095012f1c1452c4087a5ae4acc18a87050889020e0078cf4810315e4948931280ff1414280895c80df021c04040698a7e165a02fc0f903e24c8201cc2ab15a100b63ee84650fba00b495d8676805b1f74041806f00fe16642a885d9005a1a4c83584610942)) (q (ReplayFast.packedGroup 6 0x176415286830d1209d434c80010b96197c0a980790096000a03cc30711a600da01fcd330ab600fc09591951162005486587ad0112000c0818633016500de6e58d6f1b563e62006c5d9048a3b94007802f0e7a1a1c0068377006d01d67728094807f06a42ad400d8002197c01f800c80db01d4004806d177d01d60178aae80db003c1bb8c12806f000432f8a6f006e29ca01fc03714ad00ee3d7859a805f0df41c2802f072200fa017c01b001e14ec39e802f225607d2017c01b005e00ec007853b0e7a30b43178c06805f006c017800f252614ec39e80c8807700bc007862b007618a4601862d25262c1a01dd12b001e03c2017c38504ea003c025801500da2e14342853b00f62dfc39e8b87170618a431d8b7d23ca1a1c4688b7516ee0034280802f095600ea036c2750131019635186a080c714cc056405f80be01860a8868300b1017e030805f17a10186007800915820df4610405f801e31da02dc3770019014e00681511599012e1bf81570035010e041805b17c9004e3438013008602e402188d5013d010e208916d001e1a1c03180fc807b0ddc00d4033806624b431189308067004c8018053002624ac01980370d0e24a2019d1e5124e004c4958033008e1a1c36389290d0612d42808937007a31b2019c0330c562492019c92b23ca249c02589290a02197c00986850d06103449b93150066194c2bc844d1fa6010c30f908880a718844984037801e011c01b853b0d0629fc1bf8936806f003c297857909fe1b1c6368795006e13fc53683c7100e07f429d8926808f00d40298a62806b003c53d8061001e29ec0238ae7006a2b2429d868315d21a1c55980191546048c82583af011a277a00cc3c70032210c02f8ff080c30dfc499405d801e11b202dc00f10e1016600782e280af1a1c12b405587c2024a029c00f1c0100d6029893306fe00d2029c8d115ce011e0078fd8806b003c53d401d98460f1c685400d808e00343428bd4801b00d4011800d17b60154057801d194d00d6023800f00ae2f7401a8bd916f618a45e98053081a18ac5cd405380aa49b452d8053015d015e341804680ab01545ec862d15ed015602a8bdb006b1cf429d803480ab1a64023c00f0305008e011800f14e60ddc52d4023801e0df41c28b7a802300441a98009008e2b9a00ec6c718dd005600580230d06259a005c01d001600544b2400b801600764b4805b003a400c02c400b92d2002c02d895723ca257c801804b00aa015a02cc95912ba1aac4ad8b4b00fe12d402c80130d8e01744af806109861e5463640618d8e197c25a8823103e0fe41fe83fb203631b431a87952626020426588b3101a204407787a10f8a38a42d5848b01ae12bc3c5909d0daa1fa42e1806080bb256c6368795006f00dc791405b8046259a02cc22712c9015e4ad895d0046259c861880b0f2a087c4ac852f002a1cf44b240558046259c34483c712a50076011868712cd00568f2862912bd000600080150aba25b400e40538c7a09543e68cee808348bc2ec4015802a00042de801c802b1b2c2a592d7094e0c5400a865d0d22015200ac0150c8e163c0204015802a014c36580550b220ca200ac01500a61b2c3418054802b014c04a801500b24b5a02ac1f90211014e36580530b1e0d8a029c6cb021219ec071834c8003000429b801c80031b2c0d786cb000219ca024c00f0879011e1be803e8083400c14a8012807f003c5c2803f185e4a4c5878627186d00fe0078623186d00d600e800f0a9200d400d801d143500d600d801d001200d41be892a806b0dfc00dc01d001e00d400d854916f60e3c0048a728037004c01a800f0092004c00d80350a1200fc2bc81fd0b561efc7f293130c6a406a00dc01b001e07d201fc013006a1a0c029401b801e00fc01a80130d06014c02382bd0292105c0fe8387071e2dd452780fb0db6006c02a8253008101561df83c502b22dc2029c00f070e0e3c5c3800914fd011e01a8047001e0e1c1c78b73001229aa025c687002501261c3838f0d0e2ddc0048a6e808f00d40078387071e18cc31280af00124a4c51e403f80261a0c01a800f23ca0e1c01f8b7513da2e1c07f80cd00831a1c5bb403f806a0e3c341800f001229b44e88a7f01fe03340dd4035802600d4297800f006a1cf44be862923ca25da01ac00f003a25d44b7802312fe1a0c343898112e200d44bb862312f500d62bc84b50a0200d42d487c1007b1e5490740358a0200d4047803787ee175a01ac6350cc6406c4be40238d32004a00ed0030027014c02b4011801e0a3a005c0572006015c00789530d0625a4343895b0e7a13fc363895d169606f41a8880b121a1d6493f8ff312aa24e479280ae800f002c003802900f2008c0188f0f002635b400e9083006e05a47a480350021007603c800b004600c400380131ada00a476881730022045c491914b03a9004e03c800b004600c40038029030a0e5c76881d50082248c08b8011800e00a403c800b004600c478780131ada06141cb801103aa39ac4e88923021606ac753923f220a0b847984013800e00a403c800b004600c478780131e9200dc4d5401380f2002c011803101f2001c0148323002607c4841918d03aa39ac75389d1211a0f9c80b876b0dce1c6c02a81c280270194003802900f2002c01180311e1e0d4c768803d003a1a6486d8013032a) (q (ReplayFast.packedGroup 6 0x1400980028003003c00e80050016004400a802f0012011c31d80010c520032000c0050002002c00b800923ca006400380230082175a00ac02f004d003601780488013002c00d80088017002c007800d002900063438000803b1cf4000401b8d06000200cd01f0001004e29d8000801b000434285330026003200bc02f001e01f200ac00105961a1c000853b0d0a01dc52c844d05922c8c1f880c3017a07cc01f83411dca3d2c89c814102a9001e017800f000d003603b8e49059202f401f400b800a000a004c00500b9001e0288a6c800b003c0008687000e00040a8800507ae4bbc1d89015007a00ec821802f002a002427f853b004200cc00b800d243201ac012800b13ae0dfc00f400b8062010c005400782a200141eb92ef202a410c01780090032001c019800d2432019a003c001005e0024002873d008e00f40a883d725de001c80a804d0076410c03186850216006c00e8629005203d42028bc280532ab454e85011585001600080290a76001435086a522d20d72014c005005e00540048033149a00ac0164005800200bc004804b006600dc0148009005e012c0198037002a00f40a884ff000a00d405d905b0072083c4f44039822e013c5a2403580020024052400580020024017804b006600dc0028015007a054456682cb0d0a00d41388ac5117e056c05d863b1dae0ee41074005800200f4031802f002a00240f8803909fe06540c8800501f2045c16580350bb201143148ac28073000400480298a7600a201bc001001200bc0258033002a00dc02c8001007207c401b8009005e012c0198063002a00f40a884ff00a6064407c811705961a1401a8045158a2b3431d8055152a39c201cc05700720d7202cc53b1cd5015e0008059006e005471d8009005e012c0198063007a054408b818702f60764003859b00a639b402b80db156d015e00081510af20b2c34280350cb6015c0364059800200e401b80151c760024017804b006600f40a88a73159a0d7408b817b03b20b2c34280350cb62b1402bc63b1c9d00e601b80151c7600bc01e81510d4e0ee41d8817b0b3639b40128039231a002a01cc03d005e005401b8e3b077200240258033007201cc107403980020024017804b006614ec0c9403780720004004802f009600cc0318015007a05441a981f1006e0da402b84ff032203e408b82cb0d0a00d40228ac5159a18ec02a8a951e29015e02b8000808b0024022805910860bd202cc1fb13a501160a8800903f6278a01bc02f14de29cc53f803714da1d4c04d8842807300f4004802f002a054402280390002011402bc009005e012c019853b03a901160008045001200bc025803300c6005401e805300e20004004803d005e012c019806300a60da400a815102f607642cd886509be2adc1658685006a196c036863b1e29014e5378a730a0229b2022c009005e012c8288032807329cc00fca6f114a29fa00ec0011646019400f401b82a2006c1d883d6803705441eb835d075a414c0858e88802b003c0a88009002a00041df815100124ae496192ef076203cc596801d0a760084292852f010e010c00d803d02a201a4029401da02a4bbc1df92c3043a4ae4079834300020efc96180090e7a2cb495c868711f60074037802f00120aec53c401d80020efc95c868711f61a1496180090e7a2cb401e804503aa00bc01a80390bee00040a8800900da007428485010066018c54f405390ca00bc012400d81160032015c1530122486c015403da0060002016ca4d06bd00960a88009004a029c555402580120d4c2ba857f00a500860be802080334bbc1cb914b2106479a008c6850003015c012802f007a004400080190c5e00b2012d12b0032188c01240578c420092020c3f70081012652e837714e900b60168048808b011453b8c330c0a30a2022c0450bfe17ec6164045808e17dc53a400b8aae002a021c1a7001500c62b1800a800f0024003400d82a200c2001c04b0019000600080028053003c01440418a02023a01bc02f006d00d60048034807f1a2402b403187620eb2016c009005900960078031005e0ddc0128009015d00460228010807b01143904037808a0e52018c045186d00b60228a96804b0114571401f8aaa002a00cc01f0012010a00bc02f004a00ca00ac02f0061003601e80148017002c006900300b1002e025802d001a005c00c80610596002a016c00f0bd6005c1658019801a00b402d802d002e003401b8bcd00be012c00a800d0d0e14ec5dc8019175647943148bc8806f0ddc016c00f1836188460e401780b2003600680170596010200bc02d0c52005a006c009006e003200bc03f0012005a020c009005e006c1bf8032807f4a4c01f81c0805b0024016403f806e0024000800c806f003c004802f08b100b60178034802f00bc55c400d805e2afa001d29300e9000634180030d8e0004343861f0211000e00192f1001a01ec34292012035000e36386a10a4a1b1c001868500021a0c16590d521c9000e00186830d1233b497840038db6175c1d181350d8e175c1fb92f10bb20a9402086a109fe1a0c36d83310d121a141398339001209d400686990002172c32f853b22560284016901b0c6a00fc001810700f2005c01b4079825601e4592807f0096022203fc1b506ca006a03cc0f71162066486588d310ca20ac4b94003a5e2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31776 : (runProg 6 (evenMask 217) (s31776,get4 s31776 0) p31776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h89 h96 h100 h104 h116 h117 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s31776 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R Z4962 u117 117),Z780,Z780⟩,⟨(R u100 Z1739 100),Z5429,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2675,Z7119,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4302,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,Z5109,Z976,Z976⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5739 u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7282,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z456,(R Z4714 u117 117),Z456,Z456⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z5839 u117 117),Z2243,Z2243⟩,⟨Z3422,Z7543,Z3422,Z3422⟩⟩,⟨⟨Z579,Z4812,Z579,Z579⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5323 u117 117),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,⟨Z3661,(R Z7780 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5038 u117 117),Z864,Z864⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7163 u104 104),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R Z296 u69 69),Z4414,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z999,(R Z5153 u117 117),Z999,Z999⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z7348 u104 104),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z483,Z4752,Z483,Z483⟩,⟨(R u71 Z1175 71),Z5261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2274,(R Z5858 u117 117),Z2274,Z2274⟩,⟨Z3458,Z7629,Z3458,Z3458⟩⟩,⟨⟨Z625,Z4870,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5369 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2459,Z6919,Z2459,Z2459⟩,⟨Z3719,Z7812,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5062,Z906,Z906⟩,⟨(R u100 Z1853 100),Z5545,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2848,Z7199,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z329 71),Z4594,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,Z5171,Z1049,Z1049⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u126 Z3291 126),(R Z7439 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z517,Z4774,Z517,Z517⟩,⟨(R Z1232 u96 96),Z5282,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2310,Z6734,Z2310,Z2310⟩,⟨Z3525,(R Z7683 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4893,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1554 32),(R Z5386 u117 117),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2509 57),Z6988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z7837,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4214,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,(R Z5084 u117 117),Z945,Z945⟩,⟨(R (R Z1920 u69 69) u117 117),Z5584,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u54 Z2879 54),(R Z7246 u116 116),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4662,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R Z5187 u117 117),Z1105,Z1105⟩,⟨Z2198,(R Z5812 u117 117),Z2198,Z2198⟩,⟨Z3351,(R Z7474 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u28 Z552 28),Z4794,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5304,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u126 Z2382 126),(R Z6816 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,Z7722,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),Z4919,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5404 u117 117),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2619,(R Z7048 u104 104),Z2619,Z2619⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z802,Z4969,Z802,Z802⟩,⟨Z1746,Z5462,Z1746,Z1746⟩,⟨Z2684,(R Z7140 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z267,Z4330,Z267,Z267⟩,⟨Z980,Z5114,Z980,Z980⟩,⟨(R u7 Z1981 7),(R Z5747 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u123 (R u121 Z3048 121) 123),Z7287,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩⟩,⟨⟨Z467,Z4733,Z467,Z467⟩,⟨(R u7 Z1146 7),Z5216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z5845,Z2249,Z2249⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨Z587,Z4852,Z587,Z587⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5330,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2428,Z6893,Z2428,Z2428⟩,⟨Z3690,(R Z7785 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,(R Z5043 u117 117),Z888,Z888⟩,⟨(R Z1789 u36 36),Z5494,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7167,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4550,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5157,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z2024 u104 104),Z5772,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7368 u116 116),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z488,Z4759,Z488,Z488⟩,⟨(R u32 Z1200 32),Z5265,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2279 100),Z5862,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3491,Z7639,Z3491,Z3491⟩⟩,⟨⟨Z644,Z4875,Z644,Z644⟩,⟨(R (R Z1495 u89 89) u125 125),Z5373,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6928,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3733,Z7822,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,Z5070,Z910,Z910⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5562 u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2857,Z7223,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),(R Z4606 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5175,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7443,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z529,Z4778,Z529,Z529⟩,⟨(R u57 Z1244 57),Z5289,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6755,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z7701,Z3550,Z3550⟩⟩,⟨⟨Z681,(R Z4900 u117 117),Z681,Z681⟩,⟨(R u32 Z1562 32),Z5391,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 Z2522 57),Z7005,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3764,(R (R Z7844 u104 104) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4246,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z958,Z5088,Z958,Z958⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨Z2885,(R Z7260 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨(R Z2212 u59 59),Z5820,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3357,(R Z7482 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u28 Z556 28),Z4798,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1349 28),(R Z5308 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),(R Z6837 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R Z7726 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z4933 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5408 u117 117),Z1659,Z1659⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5008 u117 117),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u100 Z1752 100),Z5471,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2691 u36 36),Z7146,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z286,Z4346,Z286,Z286⟩,⟨(R u28 Z984 28),Z5143,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),Z5752,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u123 (R u121 Z3058 121) 123),Z7294,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩⟩,⟨⟨Z473,Z4741,Z473,Z473⟩,⟨(R u71 Z1161 71),Z5221,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,(R Z5849 u117 117),Z2258,Z2258⟩,⟨Z3445,Z7602,Z3445,Z3445⟩⟩,⟨⟨(R Z595 u92 92),Z4861,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5338,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2435,Z6897,Z2435,Z2435⟩,⟨Z3696,(R Z7790 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z5049,Z895,Z895⟩,⟨(R u100 Z1793 100),Z5498,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7173,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4570,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5161 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2054,Z5777,Z2054,Z2054⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7388 u104 104),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z492,(R Z4764 u117 117),Z492,Z492⟩,⟨Z1215,Z5270,Z1215,Z1215⟩,⟨(R u100 Z2283 100),(R Z5869 u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3501,Z7656,Z3501,Z3501⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4884,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u126 Z1533 126),Z5377,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2487,Z6939,Z2487,Z2487⟩,⟨Z3739,Z7827,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5074,Z915,Z915⟩,⟨Z1879,Z5572,Z1879,Z1879⟩,⟨Z2868,Z7229,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z340 7),Z4631,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R Z5179 u117 117),Z1076,Z1076⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z5803 u117 117),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3318,Z7457,Z3318,Z3318⟩⟩,⟨⟨Z543,Z4783,Z543,Z543⟩,⟨(R u57 Z1254 57),(R Z5294 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2330,Z6784,Z2330,Z2330⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩,⟨⟨Z689,Z4906,Z689,Z689⟩,⟨Z1590,Z5396,Z1590,Z1590⟩,⟨Z2576,(R Z7022 u104 104),Z2576,Z2576⟩,⟨Z3795,(R Z7849 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4274,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z968,Z5094,Z968,Z968⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨Z2913,Z7264,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z415 65),Z4690,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1125 u118 118),Z5198,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u123 Z2223 123),Z5826,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3380,(R Z7486 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u28 Z562 28),Z4804,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u123 Z1386 123),Z5313,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2396,Z6855,Z2396,Z2396⟩,⟨Z3632,(R Z7730 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z758,Z4941,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5412 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z7073,Z2658,Z2658⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z5479,Z1756,Z1756⟩,⟨(R u54 Z2729 54),Z7154,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z292,Z4359,Z292,Z292⟩,⟨(R u28 Z988 28),Z5148,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),Z5758,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7303,Z3071,Z3071⟩⟩,⟨⟨Z479,Z4746,Z479,Z479⟩,⟨(R u71 Z1169 71),Z5234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2270 100),Z5854,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3451,Z7615,Z3451,Z3451⟩⟩,⟨⟨Z599,Z4865,Z599,Z599⟩,⟨Z1458,Z5365,Z1458,Z1458⟩,⟨(R Z2451 u79 79),Z6906,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3713,(R Z7794 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z902,Z5054,Z902,Z902⟩,⟨Z1808,(R Z5505 u117 117),Z1808,Z1808⟩,⟨Z2827,Z7191,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z4579,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1038,Z5166,Z1038,Z1038⟩,⟨(R u57 Z2095 57),Z5782,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 Z3255 123),Z7420,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z500,Z4768,Z500,Z500⟩,⟨Z1227,Z5275,Z1227,Z1227⟩,⟨Z2287,Z6713,Z2287,Z2287⟩,⟨Z3517,(R Z7673 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z657,Z4889,Z657,Z657⟩,⟨(R u126 Z1545 126),Z5382,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2503,Z6978,Z2503,Z2503⟩,⟨Z3755,Z7831,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4182,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z5080,Z940,Z940⟩,⟨Z1898,Z5576,Z1898,Z1898⟩,⟨(R Z2875 u117 117),Z7241,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4650,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u54 Z1086 54),(R Z5183 u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2188 u122 122),Z5808,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3323,(R Z7463 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z547,Z4789,Z547,Z547⟩,⟨Z1331,Z5300,Z1331,Z1331⟩,⟨(R (R Z2346 u105 105) u125 125),Z6802,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3591,Z7717,Z3591,Z3591⟩⟩,⟨⟨Z703,Z4915,Z703,Z703⟩,⟨(R (R Z1603 u79 79) u96 96),Z5400,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R Z7032 u116 116),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,Z3806⟩⟩,⟨⟨⟨Z188,Z4294,Z188,Z188⟩,⟨(R u28 Z972 28),(R Z5098 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,(R Z5734 u117 117),Z1957,Z1957⟩,⟨(R (R Z2928 u104 104) u118 118),Z7277,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨Z440,Z4702,Z440,Z440⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨(R u123 Z2234 123),(R Z5834 u117 117),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3386,Z7508,Z3386,Z3386⟩⟩,⟨⟨Z573,Z4808,Z573,Z573⟩,⟨(R u28 Z1397 28),Z5319,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2407,Z6884,Z2407,Z2407⟩,⟨Z3645,(R Z7774 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z771,Z4947,Z771,Z771⟩,⟨Z1720,Z5417,Z1720,Z1720⟩,⟨Z2668,Z7079,Z2668,Z2668⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,Z4963,Z795,Z795⟩,⟨(R u100 Z1740 100),Z5458,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2677,(R Z7123 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z247,Z4306,Z247,Z247⟩,⟨Z977,Z5110,Z977,Z977⟩,⟨(R Z1975 u118 118),Z5741,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u123 (R u121 Z3045 121) 123),(R Z7283 u104 104),(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩⟩,⟨⟨Z459,(R Z4718 u117 117),Z459,Z459⟩,⟨(R u7 Z1141 7),Z5207,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z5840,Z2245,Z2245⟩,⟨Z3424,(R Z7562 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z581,Z4816,Z581,Z581⟩,⟨(R u28 Z1403 28),Z5324,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2425,Z6889,Z2425,Z2425⟩,⟨Z3663,Z7781,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,Z5039,Z879,Z879⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7164 u104 104),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z297 u69 69),Z4514,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z5154,Z1002,Z1002⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),Z7349,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z485,Z4753,Z485,Z485⟩,⟨Z1182,Z5262,Z1182,Z1182⟩,⟨Z2275,(R Z5859 u117 117),Z2275,Z2275⟩,⟨Z3471,(R Z7630 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z631,(R Z4872 u117 117),Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z5370,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,⟨Z3722,(R Z7817 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z5063,Z907,Z907⟩,⟨(R u100 Z1859 100),Z5546,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2849,(R Z7200 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),Z4598,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,Z5172,Z1051,Z1051⟩,⟨(R (R Z2157 u46 46) u58 58),Z5793,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3292 126),Z7440,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z518,Z4775,Z518,Z518⟩,⟨(R Z1233 u96 96),Z5283,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6739,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z7684,Z3545,Z3545⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4896,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1556 32),Z5388,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 Z2516 57),Z6991,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3760,(R Z7838 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4218,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z5085,Z948,Z948⟩,⟨(R (R Z1921 u69 69) u117 117),Z5586,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u54 Z2881 54),Z7247,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u71 Z366 71),Z4666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1107,(R Z5188 u117 117),Z1107,Z1107⟩,⟨Z2200,Z5814,Z2200,Z2200⟩,⟨Z3352,Z7475,Z3352,Z3352⟩⟩,⟨⟨Z553,(R Z4795 u117 117),Z553,Z553⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z6825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3609,(R Z7723 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z714 7),Z4920,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1614 32),Z5405,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2620,Z7049,Z2620,Z2620⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z4973,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u100 Z1749 100),Z5467,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2687 u36 36),Z7141,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z268,Z4334,Z268,Z268⟩,⟨(R u28 Z981 28),Z5138,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),(R Z5748 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u123 (R u121 Z3055 121) 123),(R Z7288 u116 116),(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩⟩,⟨⟨Z469,Z4734,Z469,Z469⟩,⟨(R u7 Z1148 7),(R Z5218 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z5846,Z2252,Z2252⟩,⟨Z3430,(R Z7586 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z590,Z4853,Z590,Z590⟩,⟨(R u28 Z1408 28),Z5334,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2430,Z6894,Z2430,Z2430⟩,⟨Z3691,(R Z7787 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,Z5044,Z891,Z891⟩,⟨(R Z1790 u36 36),(R Z5495 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7168 u116 116),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4554,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1019 u116 116),Z5158,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z3211,(R Z7381 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z489,Z4761,Z489,Z489⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨Z2280,(R Z5864 u117 117),Z2280,Z2280⟩,⟨Z3495,Z7642,Z3495,Z3495⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4876,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5374,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6933,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,(R Z7824 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z911,Z5071,Z911,Z911⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5566,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2858,Z7224,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z336 7),Z4614,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5176,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5799,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3304 126),Z7453,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z535,Z4779,Z535,Z535⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),Z6760,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3551,Z7702,Z3551,Z3551⟩⟩,⟨⟨Z682,Z4901,Z682,Z682⟩,⟨(R u32 Z1563 32),(R Z5393 u117 117),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,Z7006,Z2560,Z2560⟩,⟨Z3776,(R Z7845 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4250,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z964,Z5091,Z964,Z964⟩,⟨Z1925,Z5715,Z1925,Z1925⟩,⟨Z2888,Z7261,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),Z4685,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z5192,Z1114,Z1114⟩,⟨Z2220,Z5821,Z2220,Z2220⟩,⟨Z3359,Z7483,Z3359,Z3359⟩⟩,⟨⟨Z557,Z4799,Z557,Z557⟩,⟨Z1358,(R Z5309 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z6838,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,Z7727,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5409,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u59 59),Z7064,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨(R u100 Z1753 100),Z5476,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2692 u36 36),(R Z7147 u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R u28 Z985 28),(R Z5144 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u123 (R u121 Z3059 121) 123),Z7296,(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩⟩,⟨⟨Z476,Z4742,Z476,Z476⟩,⟨(R u71 Z1163 71),Z5229,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,Z5850,Z2261,Z2261⟩,⟨Z3446,(R Z7603 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z596 u92 92),Z4862,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5339,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2438,Z6898,Z2438,Z2438⟩,⟨Z3707,Z7791,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4031,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5050,Z897,Z897⟩,⟨(R u100 Z1794 100),Z5500,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7179,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4571,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5162,Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z5778,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7409 u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4765,Z493,Z493⟩,⟨Z1220,Z5271,Z1220,Z1220⟩,⟨Z2284,(R Z5870 u117 117),Z2284,Z2284⟩,⟨Z3503,(R Z7658 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4885 u117 117),Z652,Z652⟩,⟨(R u126 Z1535 126),(R Z5378 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,Z6942,Z2490,Z2490⟩,⟨Z3741,(R Z7828 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,Z4162,Z88,Z88⟩,⟨Z917,Z5077,Z917,Z917⟩,⟨Z1893,(R Z5573 u117 117),Z1893,Z1893⟩,⟨(R Z2872 u117 117),(R Z7233 u104 104),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4634 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z5180,Z1077,Z1077⟩,⟨(R (R Z2185 u105 105) u122 122),Z5804,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3319,Z7458,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u79 79),Z4784,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨Z2336,Z6789,Z2336,Z2336⟩,⟨Z3581,(R Z7713 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z692,Z4911,Z692,Z692⟩,⟨Z1592,Z5397,Z1592,Z1592⟩,⟨(R u54 Z2579 54),Z7026,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3799,Z7850,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4278,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z969,Z5095,Z969,Z969⟩,⟨(R u54 Z1936 54),(R Z5728 u117 117),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),(R Z7273 u104 104),(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4694 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u118 118),Z5199,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2224,(R Z5828 u117 117),Z2224,Z2224⟩,⟨Z3382,Z7487,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z563 28),Z4805,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u123 Z1387 123),Z5316,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,⟨Z3633,Z7731,Z3633,Z3633⟩⟩,⟨⟨(R u32 Z761 32),Z4944,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1692 65),(R Z5413 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u123 Z2659 123),Z7075,(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5484 u117 117),Z1757,Z1757⟩,⟨Z2735,(R Z7156 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z293,Z4362,Z293,Z293⟩,⟨Z989,Z5150,Z989,Z989⟩,⟨(R u7 Z1997 7),Z5759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u28 Z3091 28),Z7316,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z480,(R Z4747 u117 117),Z480,Z480⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2271,Z5855,Z2271,Z2271⟩,⟨Z3452,(R Z7624 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z609,Z4866,Z609,Z609⟩,⟨Z1461,Z5366,Z1461,Z1461⟩,⟨(R Z2452 u79 79),Z6913,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3715,Z7795,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,Z5057,Z903,Z903⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨Z2830,Z7193,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),Z4582,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,(R Z5168 u117 117),Z1041,Z1041⟩,⟨(R u57 Z2099 57),(R Z5783 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u123 Z3256 123),Z7425,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨(R Z1229 u96 96),Z5279,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2288 100),Z6727,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3519,Z7674,Z3519,Z3519⟩⟩,⟨⟨Z663,(R Z4890 u117 117),Z663,Z663⟩,⟨(R u126 Z1546 126),Z5383,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u104 104),Z6985,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3756,(R Z7832 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4186,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,Z5081,Z941,Z941⟩,⟨Z1899,Z5580,Z1899,Z1899⟩,⟨Z2876,(R Z7243 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5184,Z1088,Z1088⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z3326,Z7464,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z549 28),Z4790,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z5301,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6804 u116 116),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3593,(R Z7718 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z704,Z4916,Z704,Z704⟩,⟨(R (R Z1604 u79 79) u96 96),Z5401,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7036 u116 116),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4297 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z5099,Z973,Z973⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),(R Z7278 u104 104),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z450,Z4703,Z450,Z450⟩,⟨(R u7 Z1132 7),Z5203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u123 Z2235 123),Z5836,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3388,Z7518,Z3388,Z3388⟩⟩,⟨⟨Z574,(R Z4809 u117 117),Z574,Z574⟩,⟨(R u28 Z1398 28),Z5320,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2409,Z6885,Z2409,Z2409⟩,⟨Z3647,Z7776,Z3647,Z3647⟩⟩,⟨⟨(R u32 Z774 32),(R Z4948 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1729,Z5421,Z1729,Z1729⟩,⟨Z2670,Z7084,Z2670,Z2670⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,Z4964,Z797,Z797⟩,⟨(R u100 Z1741 100),(R Z5460 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2679,Z7124,Z2679,Z2679⟩⟩,⟨⟨Z262,Z4310,Z262,Z262⟩,⟨(R u28 Z978 28),Z5112,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5742,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u123 (R u121 Z3046 121) 123),(R (R Z7285 u104 104) u116 116),(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩⟩,⟨⟨Z460,Z4722,Z460,Z460⟩,⟨(R u7 Z1143 7),Z5208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,Z5841,Z2246,Z2246⟩,⟨Z3425,Z7563,Z3425,Z3425⟩⟩,⟨⟨Z583,Z4820,Z583,Z583⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5325,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2426,Z6890,Z2426,Z2426⟩,⟨Z3670,(R Z7782 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,Z5041,Z885,Z885⟩,⟨(R Z1787 u36 36),(R Z5490 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7165 u104 104) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z298 u69 69),Z4535,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1008,Z5155,Z1008,Z1008⟩,⟨(R u71 Z2022 71),(R Z5770 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z7362,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z486,Z4757,Z486,Z486⟩,⟨(R u32 Z1193 32),Z5263,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z2276 100),Z5860,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3472,Z7631,Z3472,Z3472⟩⟩,⟨⟨Z632,Z4873,Z632,Z632⟩,⟨Z1475,Z5371,Z1475,Z1475⟩,⟨Z2463,Z6923,Z2463,Z2463⟩,⟨Z3729,Z7819,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5067,Z908,Z908⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5547 u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2850,Z7201,Z2850,Z2850⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4602,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1054,Z5173,Z1054,Z1054⟩,⟨(R (R Z2159 u46 46) u58 58),Z5794,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3293 126),Z7441,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z519,Z4776,Z519,Z519⟩,⟨(R Z1234 u96 96),Z5286,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6744,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R Z7687 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z679,(R Z4898 u117 117),Z679,Z679⟩,⟨(R u32 Z1557 32),Z5389,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 Z2518 57),Z7001,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z7839,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4226,Z141,Z141⟩,⟨Z952,Z5086,Z952,Z952⟩,⟨(R (R Z1922 u69 69) u117 117),Z5711,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u54 Z2882 54),Z7258,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u71 Z368 71),Z4667,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R Z5189 u117 117),Z1108,Z1108⟩,⟨Z2207,Z5815,Z2207,Z2207⟩,⟨Z3353,(R Z7480 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z554 28),Z4796,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1346 28),Z5306,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),Z6830,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3610,(R Z7724 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),Z4931,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5406,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2623,Z7055,Z2623,Z2623⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u79 79) u96 96),Z4978,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u100 Z1750 100),(R Z5469 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2689 u36 36),(R Z7143 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z270,Z4338,Z270,Z270⟩,⟨Z982,Z5139,Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5749 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u123 (R u121 Z3056 121) 123),Z7289,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩⟩,⟨⟨Z470,Z4735,Z470,Z470⟩,⟨(R u7 Z1149 7),Z5219,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z5847 u117 117),Z2254,Z2254⟩,⟨Z3441,Z7587,Z3441,Z3441⟩⟩,⟨⟨(R Z593 u92 92),Z4857,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1410 28),Z5335,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2432,Z6895,Z2432,Z2432⟩,⟨Z3692,(R Z7788 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4022,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z5045,Z892,Z892⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7171,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4562,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5159,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2052 u36 36),(R Z5775 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3231,(R Z7383 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z490,Z4762,Z490,Z490⟩,⟨Z1209,Z5267,Z1209,Z1209⟩,⟨Z2281,Z5866,Z2281,Z2281⟩,⟨Z3498,Z7653,Z3498,Z3498⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4882,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5375,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2479 u64 64),Z6935,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3737,(R (R Z7825 u104 104) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z913,Z5072,Z913,Z913⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5568 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2859,(R Z7225 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z338 7),Z4618,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5177,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2175,Z5800,Z2175,Z2175⟩,⟨(R Z3315 u96 96),Z7454,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R Z540 u79 79),Z4781,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u57 Z1250 57),Z5292,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2323,Z6761,Z2323,Z2323⟩,⟨Z3563,(R Z7703 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z683,Z4903,Z683,Z683⟩,⟨Z1566,Z5394,Z1566,Z1566⟩,⟨(R u54 Z2572 54),(R Z7007 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3789,(R (R Z7846 u104 104) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4254,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z966,Z5092,Z966,Z966⟩,⟨(R u54 Z1927 54),Z5719,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2890 54),Z7262,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1116,Z5193,Z1116,Z1116⟩,⟨(R u123 Z2221 123),(R Z5824 u117 117),(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨Z3372,(R Z7484 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u28 Z558 28),Z4802,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1384,Z5310,Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6852,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3619,(R Z7728 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),Z4937,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5410,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u123 Z2656 123),Z7069,(R u123 Z2656 123),(R u123 Z2656 123)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5017 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1754 100),(R Z5477 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u54 Z2720 54),Z7148,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z289,Z4351,Z289,Z289⟩,⟨Z986,Z5145,Z986,Z986⟩,⟨(R u7 Z1993 7),Z5755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u123 (R u121 Z3060 121) 123),Z7298,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩⟩,⟨⟨Z477,Z4744,Z477,Z477⟩,⟨(R u71 Z1165 71),(R Z5231 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u36 36),Z5851,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3447,Z7604,Z3447,Z3447⟩⟩,⟨⟨(R Z597 u92 92),Z4863,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1418 28),Z5363,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2449 u79 79),(R Z6899 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3708,(R Z7792 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5051 u117 117),Z899,Z899⟩,⟨(R u100 Z1797 100),(R Z5503 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2825,Z7184,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4574 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,Z5163,Z1025,Z1025⟩,⟨(R u57 Z2086 57),Z5780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3242 123),Z7414,(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨Z496,Z4766,Z496,Z496⟩,⟨Z1221,Z5272,Z1221,Z1221⟩,⟨(R u100 Z2285 100),(R Z5871 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3505,Z7669,Z3505,Z3505⟩⟩,⟨⟨Z653,Z4887,Z653,Z653⟩,⟨(R u126 Z1536 126),Z5380,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2501 u104 104),Z6955,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3750,Z7829,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4171,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z5078,Z926,Z926⟩,⟨Z1894,Z5574,Z1894,Z1894⟩,⟨(R Z2873 u117 117),(R Z7236 u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4642,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5181,Z1079,Z1079⟩,⟨(R (R Z2186 u105 105) u122 122),Z5805,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3321,(R Z7459 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u79 79),Z4785,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1291 28),Z5297,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2342 u105 105) u125 125),Z6790,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3585,Z7714,Z3585,Z3585⟩⟩,⟨⟨Z701,Z4912,Z701,Z701⟩,⟨(R (R Z1600 u79 79) u96 96),Z5398,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2584 u58 58),(R Z7027 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3800,(R Z7851 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4286,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z970,Z5096,Z970,Z970⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨(R (R Z2926 u116 116) u118 118),Z7274,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4695 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1127 u118 118),Z5200,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u123 Z2232 123),(R Z5832 u117 117),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3384,(R Z7488 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u28 Z565 28),Z4806,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5317,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2402,(R Z6874 u104 104),Z2402,Z2402⟩,⟨Z3642,(R Z7732 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u32 Z768 32),Z4945,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1698 65),(R Z5414 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2662 u113 113) u116 116),(R Z7077 u104 104),(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5032 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨Z2738,(R Z7158 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R Z294 u69 69),Z4366,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z990 28),Z5151,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2016 71),(R Z5764 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7339,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z481,Z4749,Z481,Z481⟩,⟨(R u71 Z1172 71),Z5259,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2272,Z5856,Z2272,Z2272⟩,⟨Z3454,Z7627,Z3454,Z3454⟩⟩,⟨⟨Z620,Z4868,Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5367,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2453 u79 79),(R Z6915 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3716,(R Z7796 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z5058,Z904,Z904⟩,⟨(R u100 Z1846 100),Z5508,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2836,Z7195,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),Z4586,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,Z5169,Z1044,Z1044⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨Z3257,Z7435,Z3257,Z3257⟩⟩,⟨⟨Z514,Z4770,Z514,Z514⟩,⟨(R Z1230 u96 96),Z5280,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2291,Z6731,Z2291,Z2291⟩,⟨Z3521,(R Z7676 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4891,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),Z5384,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2505 u104 104),Z6986,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3757,(R Z7833 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4190,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z5082,Z942,Z942⟩,⟨Z1902,(R Z5581 u117 117),Z1902,Z1902⟩,⟨(R Z2877 u117 117),Z7244,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4655,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z5185,Z1103,Z1103⟩,⟨Z2194,Z5810,Z2194,Z2194⟩,⟨Z3328,Z7465,Z3328,Z3328⟩⟩,⟨⟨Z550,Z4792,Z550,Z550⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z5302,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u126 Z2377 126),Z6807,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3594,Z7719,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),(R Z4917 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u79 79),Z5402,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7038,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4298 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,Z5100,Z974,Z974⟩,⟨(R (R Z1971 u104 104) u118 118),Z5737,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),Z7279,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,Z4706,Z452,Z452⟩,⟨(R u7 Z1135 7),(R Z5204 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u105 105),Z5837,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3390,Z7535,Z3390,Z3390⟩⟩,⟨⟨Z576,Z4810,Z576,Z576⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5321,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2411,Z6886,Z2411,Z2411⟩,⟨Z3649,(R Z7777 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u32 Z777 32),Z4950,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1732,Z5425,Z1732,Z1732⟩,⟨Z2671,(R Z7093 u116 116),Z2671,Z2671⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z4965,Z799,Z799⟩,⟨Z1744,Z5461,Z1744,Z1744⟩,⟨Z2681,(R Z7126 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z265,Z4311,Z265,Z265⟩,⟨(R u28 Z979 28),Z5113,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1977,Z5745,Z1977,Z1977⟩,⟨(R u123 (R u121 Z3047 121) 123),(R Z7286 u104 104),(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩⟩,⟨⟨Z464,Z4730,Z464,Z464⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z5844,Z2248,Z2248⟩,⟨Z3427,Z7579,Z3427,Z3427⟩⟩,⟨⟨Z585,Z4825,Z585,Z585⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5326,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2427,Z6892,Z2427,Z2427⟩,⟨Z3689,Z7783,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z5042,Z887,Z887⟩,⟨(R Z1788 u36 36),Z5492,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7166 u104 104),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z5156,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),Z5771,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),Z7366,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z487,Z4758,Z487,Z487⟩,⟨(R u32 Z1197 32),(R Z5264 u117 117),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2277 100),Z5861,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3489,(R Z7638 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z635,Z4874,Z635,Z635⟩,⟨Z1487,Z5372,Z1487,Z1487⟩,⟨Z2472,Z6925,Z2472,Z2472⟩,⟨Z3732,(R Z7821 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z5069 u117 117),Z909,Z909⟩,⟨(R (R u100 Z1866 100) u104 104),Z5556,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2856,Z7220,Z2856,Z2856⟩⟩,⟨⟨Z334,Z4603,Z334,Z334⟩,⟨(R Z1070 u69 69),(R Z5174 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2160 u58 58),Z5795,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3301 126),(R Z7442 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z522,Z4777,Z522,Z522⟩,⟨(R u57 Z1242 57),(R Z5288 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6749,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R Z7700 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z680,(R Z4899 u117 117),Z680,Z680⟩,⟨(R u32 Z1560 32),Z5390,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 Z2521 57),Z7003,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3763,(R Z7842 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z162,Z4235,Z162,Z162⟩,⟨Z954,Z5087,Z954,Z954⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5713 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2884,Z7259,Z2884,Z2884⟩⟩,⟨⟨(R Z386 u104 104),Z4670,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1110,Z5190,Z1110,Z1110⟩,⟨(R Z2210 u59 59),Z5816,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3355,(R (R Z7481 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z555,Z4797,Z555,Z555⟩,⟨(R u28 Z1347 28),(R Z5307 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),Z6835,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,(R (R Z7725 u104 104) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),Z4932,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5407,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2629,Z7059,Z2629,Z2629⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z808 u79 79) u96 96),Z5006,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1751 100),Z5470,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2690 u36 36),Z7144,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z285,Z4342,Z285,Z285⟩,⟨Z983,Z5142,Z983,Z983⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u123 (R u121 Z3057 121) 123),(R Z7292 u116 116),(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,(R Z5848 u117 117),Z2255,Z2255⟩,⟨Z3443,Z7601,Z3443,Z3443⟩⟩,⟨⟨Z594,Z4859,Z594,Z594⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5336 u117 117),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2433,(R Z6896 u104 104),Z2433,Z2433⟩,⟨Z3694,(R (R Z7789 u104 104) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z35,Z4026,Z35,Z35⟩,⟨Z894,Z5046,Z894,Z894⟩,⟨(R u100 Z1792 100),Z5497,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7172 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4566,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5160,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2053 u36 36),Z5776,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7384,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4763,Z491,Z491⟩,⟨Z1212,Z5268,Z1212,Z1212⟩,⟨(R u100 Z2282 100),Z5868,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3500,(R Z7655 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4883,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5376,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6937,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3738,(R Z7826 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z914,Z5073,Z914,Z914⟩,⟨Z1871,Z5569,Z1871,Z1871⟩,⟨Z2860,Z7226,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z339 7),Z4619,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5178,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨Z3317,(R Z7456 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z541 u79 79),Z4782,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u57 Z1253 57),Z5293,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,Z6775,Z2325,Z2325⟩,⟨Z3564,Z7704,Z3564,Z3564⟩⟩,⟨⟨Z685,Z4905,Z685,Z685⟩,⟨Z1579,Z5395,Z1579,Z1579⟩,⟨(R u54 Z2573 54),(R Z7020 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3793,(R (R Z7848 u104 104) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4270,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z967,Z5093,Z967,Z967⟩,⟨Z1928,(R Z5721 u117 117),Z1928,Z1928⟩,⟨Z2897,(R Z7263 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z402 1),Z4687,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1124 u118 118),Z5197,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2222,Z5825,Z2222,Z2222⟩,⟨Z3378,Z7485,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z560 28),Z4803,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u123 Z1385 123),Z5312,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R u126 Z2394 126),Z6853,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),Z4938,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5411,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u123 Z2657 123),Z7071,(R u123 Z2657 123),(R u123 Z2657 123)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3974,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5018,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5478,Z1755,Z1755⟩,⟨(R u54 Z2723 54),(R Z7153 u104 104),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z291,(R Z4354 u117 117),Z291,Z291⟩,⟨(R u28 Z987 28),Z5146,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),(R Z5757 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u123 Z3069 123),Z7300,(R u123 Z3069 123),(R u123 Z3069 123)⟩⟩,⟨⟨Z478,Z4745,Z478,Z478⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2269,Z5852,Z2269,Z2269⟩,⟨Z3449,Z7614,Z3449,Z3449⟩⟩,⟨⟨(R Z598 u92 92),(R Z4864 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1447,Z5364,Z1447,Z1447⟩,⟨(R Z2450 u79 79),Z6900,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3710,Z7793,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,(R Z5052 u117 117),Z901,Z901⟩,⟨(R u100 Z1799 100),(R Z5504 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2826,Z7189,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),Z4577,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5164,Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3244 123),Z7419,(R u123 Z3244 123),(R u123 Z3244 123)⟩⟩,⟨⟨Z499,Z4767,Z499,Z499⟩,⟨Z1224,(R Z5273 u117 117),Z1224,Z1224⟩,⟨(R u100 Z2286 100),Z5872,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3506,(R Z7671 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z654,Z4888,Z654,Z654⟩,⟨(R u126 Z1544 126),Z5381,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2502 u104 104),Z6971,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3754,(R Z7830 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4179,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z5079,Z938,Z938⟩,⟨Z1897,Z5575,Z1897,Z1897⟩,⟨(R Z2874 u117 117),Z7239,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4646,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z5182,Z1082,Z1082⟩,⟨(R (R Z2187 u105 105) u122 122),Z5806,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3322,Z7460,Z3322,Z3322⟩⟩,⟨⟨Z546,Z4788,Z546,Z546⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5299 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6793,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3589,(R Z7716 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z702,Z4914,Z702,Z702⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5399 u117 117),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R Z7030 u104 104),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3805,(R Z7852 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4290,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z971,Z5097,Z971,Z971⟩,⟨Z1955,Z5732,Z1955,Z1955⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z7276 u116 116),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4699,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1128 u118 118),Z5201,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2233,(R Z5833 u117 117),Z2233,Z2233⟩,⟨Z3385,(R Z7499 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u28 Z566 28),Z4807,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5318,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2404,(R Z6879 u116 116),Z2404,Z2404⟩,⟨Z3644,Z7772,Z3644,Z3644⟩⟩,⟨⟨(R u32 Z770 32),Z4946,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z5415,Z1712,Z1712⟩,⟨Z2667,Z7078,Z2667,Z2667⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3985,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5036,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5486,Z1763,Z1763⟩,⟨(R Z2745 u61 61),Z7159,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z295 u69 69),Z4403,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z997,Z5152,Z997,Z997⟩,⟨(R u71 Z2018 71),Z5766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u123 Z3103 123),(R Z7341 u116 116),(R u123 Z3103 123),(R u123 Z3103 123)⟩⟩,⟨⟨Z482,Z4750,Z482,Z482⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2273 100),(R Z5857 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3456,(R Z7628 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z621,Z4869,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5368,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6916,Z2454,Z2454⟩,⟨Z3718,(R Z7809 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z5059,Z905,Z905⟩,⟨(R u100 Z1848 100),Z5540,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2839,Z7198,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),Z4590,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,Z5170,Z1046,Z1046⟩,⟨Z2145,(R Z5785 u117 117),Z2145,Z2145⟩,⟨(R Z3261 u125 125),Z7437,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z515,Z4773,Z515,Z515⟩,⟨Z1231,(R Z5281 u117 117),Z1231,Z1231⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,⟨Z3524,(R Z7678 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4892,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨(R Z2506 u104 104),(R Z6987 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3758,(R (R Z7835 u104 104) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4194,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5083,Z943,Z943⟩,⟨(R Z1919 u69 69),(R Z5582 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2878,Z7245,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R Z4658 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1104,Z5186,Z1104,Z1104⟩,⟨Z2196,(R Z5811 u117 117),Z2196,Z2196⟩,⟨Z3337,Z7470,Z3337,Z3337⟩⟩,⟨⟨Z551,Z4793,Z551,Z551⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z5303 u117 117),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u126 Z2380 126),Z6814,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,(R Z7721 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),Z4918,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5403,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2613,Z7044,Z2613,Z2613⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),Z5101,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5738,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7281 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,Z4707,Z453,Z453⟩,⟨(R u7 Z1137 7),Z5205,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨Z3413,(R Z7537 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z577,Z4811,Z577,Z577⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5322,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2413,Z6887,Z2413,Z2413⟩,⟨Z3651,Z7778,Z3651,Z3651⟩⟩,⟨⟨(R u32 Z778 32),Z4952,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1735 u36 36),(R Z5427 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2673,(R Z7116 u116 116),Z2673,Z2673⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31776 ok31776)
