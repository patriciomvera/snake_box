import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s32657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 7453376409769309945894) (lf 90117)) (node (lf 1026919682631049378) (lf 963864884028997672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 42336231399437) (lf 8043744296414825070664) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 7231799293808627335180) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 98965106671668) (lf 972886378143219782) (lf 1155085)) (node (lf 97318390243469) (lf 136347495694376) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1053959967663194198) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 7231817312605183361044) (lf 2007219) (lf 2007219))) (node (node (lf 5704425491) (lf 963886874261880843) (lf 5704425491) (lf 5704425491)) (node (lf 172627285393434) (lf 98962489425972) (lf 172627285393434) (lf 172627285393434)) (node (lf 5973401673) (lf 6124949611188743929864) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 738672809240461334) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 7895981168451274506268) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 1026938369496236086) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510288977) (lf 7453232278088559411208) (lf 6510288977) (lf 6510288977)) (node (lf 3342667) (lf 747685506053357600) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 9060024331) (lf 7969822195638356869162) (lf 1597603)) (node (lf 11208507526) (lf 109955995058216) (lf 11208507526) (lf 11208507526)) (node (lf 121510062301381) (lf 8634103157169387765832) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458690250) (lf 7674566187574735667212) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 918828891648401540) (lf 1116991671687872523) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365801) (lf 900814488306401324) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 9150639022727563657306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147481) (lf 6493992585651732906004) (lf 8121147481) (lf 8121147481))) (node (node (lf 954862087519248530) (lf 1053959967663112203) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13624729795) (lf 9150503893848021368884) (lf 13624729795) (lf 13624729795)) (node (lf 1117012018962530504) (lf 7231790284410349322248) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3408169) (lf 7305739397988488773654) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489084564) (lf 1026906483658768412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964745) (lf 1117021358502264886) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 792708308187611144) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 6272640672762163413028) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 891809490222497840) (lf 10000375941)) (node (lf 57727649128485) (lf 954873077803057192) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 1053954470105055308) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 6789167508031340363788) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 116553870163979) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 918828888426643500) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1103483072902791176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 792714905257377812) (lf 3195139) (lf 3195139))) (node (node (lf 3825393685) (lf 128649974775819) (lf 3825393685) (lf 3825393685)) (node (lf 117111747289283) (lf 1035926877187604532) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245066907) (lf 675614717875765256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 936831192845123606) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 8486421093999130017820) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 1117009263874179130) (lf 119311039013063) (lf 119311039013063)) (node (lf 1099008066820260004) (lf 8191246156226359771144) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 792723701350400036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 126452897726504) (lf 972878681561825336) (lf 1122313)) (node (lf 128654404575394) (lf 1035944469373550632) (lf 128654404575394) (lf 128654404575394)) (node (lf 16040845519) (lf 1026937269984690260) (lf 16040845519) (lf 16040845519)) (node (lf 16040730801) (lf 7969885229540465754124) (lf 16040730801) (lf 16040730801))) (node (node (lf 7674638256168252833928) (lf 1026930675263766600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512781245968695318) (lf 1026915279752134700) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311441649815) (lf 1103500666968145956) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 972858890352525332) (lf 3260685) (lf 3260685))) (node (node (lf 5973155873) (lf 900805692213231644) (lf 5973155873) (lf 5973155873)) (node (lf 8412670172895966150788) (lf 981894675969933366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690034767) (lf 8191075019440519381000) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 7305676349792728727578) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338083) (lf 9150566931048665137180) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 1117018059967332410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 6124985642184786214924) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506535) (lf 6789194543922755797030) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 8781559997477323096102) (lf 548875)) (node (lf 1026919682631049348) (lf 1053936877918584872) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1495239061920104460) (lf 8634040106774604464200) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1925227) (lf 675616916899020812) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 918833285130780683) (lf 999913473465630800) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1117021358502264872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 134155586912434) (lf 6051252713483388846100) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 5704425477) (lf 116554675683339) (lf 5704425477) (lf 5704425477)) (node (lf 1515681) (lf 7822320306140008218676) (lf 1515681) (lf 1515681)) (node (lf 6510288981) (lf 7231754255613330292744) (lf 6510288981) (lf 6510288981)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635340) (lf 8633850931400998748188) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8486466154191170060422) (lf 119853210615862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738332016672) (lf 747672311913824264) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457357) (lf 7969822190140798730272) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 810733703893778460) (lf 7674755355251759988778) (lf 1409359877)) (node (lf 26940786663461) (lf 6442893352) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 9150639012831959007304) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071985919098699946) (lf 6272631652368769122316) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 116557292929078) (lf 385035) (lf 385035)) (node (lf 1369121227842846736) (lf 1116987273641410604) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1531272257522516036) (lf 1053968763756265568) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712106200) (lf 7969732111551181389844) (lf 16712106200) (lf 16712106200))) (node (node (lf 1237015) (lf 119855827910746) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 8486457135990288580660) (lf 15235375299) (lf 15235375299)) (node (lf 136354006221000) (lf 666607518621007880) (lf 136354006221000) (lf 136354006221000)) (node (lf 3375405) (lf 7305793441184017317910) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 85768349892636) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 981894675969933370) (lf 44535120437257) (lf 44535120437257)) (node (lf 8634112179769926238370) (lf 7969822176946659196936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408215) (lf 7674593222366639472676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 98965106622504) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 31339370061833) (lf 1026930672914726952) (lf 31339370061833) (lf 31339370061833)) (node (lf 6375989319) (lf 8634112166567665778764) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 7453277316283856453644) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 126450682773515) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 7896161321232462676012) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 1103463281961631756) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 5972959255) (lf 1035953265466703883) (lf 5972959255) (lf 5972959255)) (node (lf 125907840344261) (lf 9150611980239078457396) (lf 125907840344261) (lf 125907840344261)) (node (lf 999920078253801626) (lf 6789095448238279049224) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522869) (lf 7231844337501482516506) (lf 3522869) (lf 3522869))) (node (node (lf 87650737709102135901454371) (lf 954848889352650780) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912455598217) (lf 1117010363385823290) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 909801898499457032) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 7453367401470543560740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899282953) (lf 94561892663307) (lf 7969903274725300846660) (lf 4899282953)) (node (lf 1417261) (lf 117654187327528) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 8486529211176512684116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 130857723101360) (lf 936825695286984716) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10134659219) (lf 1053952271081603083) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 9150611975841031946284) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176150) (lf 1103500668310323256) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244303) (lf 6493974572352735019030) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028833030733832) (lf 981870486713860124) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 56630151028807) (lf 1117002666804314166) (lf 56630151028807) (lf 56630151028807)) (node (lf 12913153249393756454942) (lf 6493992579054663139336) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293509) (lf 792718203792261146) (lf 3293509) (lf 3293509))) (node (node (lf 55528894341157) (lf 1116978477548699676) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 7896125307828606435400) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857387475110) (lf 7231790286609372577804) (lf 130857387475110) (lf 130857387475110)) (node (lf 3359083) (lf 7231952430489609371686) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 972868785957175334) (lf 1204357)) (node (lf 56628540153895) (lf 918833285130780712) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301387) (lf 8486484168583169130568) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630363545428901930) (lf 7305604284502109274124) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95117487743109) (lf 963869282075574283) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 8043591158634331406380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 1026940568519573594) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 7231844334202947633172) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670547) (lf 1053958868151468043) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 8412616116499787612212) (lf 4765294659) (lf 4765294659)) (node (lf 66526963769417) (lf 630578721601978376) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359011) (lf 8191102048734865047574) (lf 3359011) (lf 3359011))) (node (node (lf 88521223397517) (lf 8043591149838238384156) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 126450683084854) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181492323) (lf 765686710423339016) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 882793494874718240) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 954848891969896476) (lf 7305739412282139934768) (lf 2483134469)) (node (lf 31339370061863) (lf 136347495350312) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707800064226900869260) (lf 8634040108973627719756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 7969732107153134878732) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 119852807667723) (lf 1187975) (lf 1187975)) (node (lf 1450129) (lf 8043681230626878980140) (lf 1450129) (lf 1450129)) (node (lf 121510599237843) (lf 9150639028225121796196) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007261) (lf 7305658332095684329492) (lf 2007261) (lf 2007261))) (node (node (lf 5838725143) (lf 1053962166686400523) (lf 5838725143) (lf 5838725143)) (node (lf 55531042054213) (lf 963869282746941492) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506477) (lf 882787997316579350) (lf 3506477) (lf 3506477))) (node (node (lf 6375596059) (lf 7896107269240841109532) (lf 6375596059) (lf 6375596059)) (node (lf 57730333810761) (lf 1053952271081603130) (lf 57730333810761) (lf 57730333810761)) (node (lf 1603338648727339076) (lf 7674728314962298044424) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359067) (lf 7674611236765148987428) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 109960223064104) (lf 882806689014251576) (lf 73735)) (node (lf 89464347826477860678582308) (lf 954875276826345512) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027448519) (lf 8412679184486756958292) (lf 14027448519) (lf 14027448519)) (node (lf 1958119) (lf 7453313345080875483148) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 954873081225707592) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 8486457131592242069548) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 1103483073842315286) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 882786897804951572) (lf 3178761) (lf 3178761))) (node (node (lf 2214764553) (lf 1053968763756265483) (lf 2214764553) (lf 2214764553)) (node (lf 125908377247941) (lf 109955995090998) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853197) (lf 6051252706886319079432) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 6272631660065350516762) (lf 3522871) (lf 3522871))) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 7969930299079227113608) (lf 1053962166686400570) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 57731273252903) (lf 8191327221019652587528) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 7969885242734605287460) (lf 3424613) (lf 3424613)))) (node (node (node (lf 900799099506311300) (lf 954857688062918700) (lf 972885278631592004) (lf 900799099506311300)) (node (lf 26941055082509) (lf 119853210615848) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 9150639019429028773972) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 6493929535256949604372) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 981896874993221643) (lf 10403111059) (lf 10403111059)) (node (lf 8120639543) (lf 900818886352879668) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1103500669249847366) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7969714098252183502870) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 1053928081825529884) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 963886874261880886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967070927) (lf 7674584199774221926408) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 6493992592248802672672) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499043) (lf 9150620974244193681436) (lf 99517413499043) (lf 99517413499043)) (node (lf 981897982156300482) (lf 9150503904843137646664) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 57731273498665) (lf 7969660049559096819724) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506539) (lf 7969822193439333613606) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7969786166841337839658) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1035926877187244072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871749) (lf 1035937872303882312) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962059) (lf 6051252709085342334988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479093893) (lf 1035926879402246196) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 900814488306368556) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8486529214475047567450) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 981902372551442443) (lf 117110136348821) (lf 117110136348821)) (node (lf 13356277955) (lf 7822338320538517733428) (lf 13356277955) (lf 13356277955)) (node (lf 119311441764553) (lf 6051198663690790535176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 7305703369191469744150) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682645) (lf 8633886960198017777692) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852103) (lf 1053967664244621366) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772459235) (lf 7453277314084833198088) (lf 15772459235) (lf 15772459235)) (node (lf 3342673) (lf 7969930276531855818784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 7674728336952530599984) (lf 9463472261)) (node (lf 57728185999399) (lf 125351036928040) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 8486484170782192386124) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 6494001588452941152268) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 136348502523958) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9150485875051465343020) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 1103464381204840456) (lf 121510599237781) (lf 121510599237781)) (node (lf 1949918) (lf 747678908983590932) (lf 1949918) (lf 1949918))) (node (node (lf 117657878806662) (lf 125351037239307) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926681115941660810297348) (lf 8412697181293080428596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 8781541974282720559126) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884652048) (lf 8486403079600620503068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99135754527527676485861384) (lf 1117004865827602490) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1603338648727093284) (lf 8781532959386884407304) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490139) (lf 6789194542823244169252) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 9060483112) (lf 8781541992974418231352) (lf 1122439)) (node (lf 58827831877675) (lf 963886874261880872) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 8412697198885266473044) (lf 14966972619) (lf 14966972619)) (node (lf 16040943823) (lf 7674728317161321299980) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 981894675969933323) (lf 14026940553) (lf 14026940553)) (node (lf 1098977826827436180) (lf 981879283209945132) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110882003) (lf 1103500666699710496) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326217) (lf 7674755343157132083220) (lf 3326217) (lf 3326217))) (node (node (lf 5972860937) (lf 1117021358502264843) (lf 5972860937) (lf 5972860937)) (node (lf 8412670172896167502018) (lf 136347495383094) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 7231844327605877866504) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 7674593216869081333786) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 8634040082585348653084) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 128649974775866) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 108203214755541699262988326) (lf 5534689831825006821388) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359079) (lf 8191327236412815376420) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 1053936877918584843) (lf 8781560015069509140550) (lf 106507)) (node (lf 1351106279510409228) (lf 1117012562409111592) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724066449) (lf 8634058128869695373398) (lf 114912724066449) (lf 114912724066449)) (node (lf 679987) (lf 7969669061156398088212) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1035940071326973963) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1053941275965177908) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 5534653800828964536328) (lf 5973401685) (lf 5973401685)) (node (lf 3522841) (lf 6493992586751244533782) (lf 3522841) (lf 3522841))) (node (node (lf 119857237680274) (lf 774704901707366428) (lf 119857237680274) (lf 119857237680274)) (node (lf 118210990497987) (lf 1053958868151468086) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332690018337) (lf 6494001586253917896712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 6494001599448057430048) (lf 3490121) (lf 3490121))) (node (node (lf 125906229502117) (lf 94561892663336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398212802) (lf 8412670170690432434248) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500738633) (lf 6051207673089068548108) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 7969885243834116915238) (lf 286725)) (node (lf 1026915284114751620) (lf 981879282806915112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 963880277863219272) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 7453160222693544607756) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42334217707533) (lf 98959939239947) (lf 999907975907491910) (lf 42334217707533)) (node (lf 130304007577765) (lf 1035953265466703912) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1117010363385905238) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7305604288900155785236) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509587) (lf 981901276059746388) (lf 46731190509587) (lf 46731190509587)) (node (lf 172627285327898) (lf 1053941275965210676) (lf 172627285327898) (lf 172627285327898)) (node (lf 8120901719) (lf 6272523563778688778248) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 6272640665065582018582) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 774704904257503260) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 1035945568885194806) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332287299617) (lf 7674593206973476683784) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375437) (lf 7453250305681208459296) (lf 3375437) (lf 3375437)))) (node (node (node (lf 873787397950718084) (lf 98965106622475) (lf 7453367404769078444074) (lf 873787397950718084)) (node (lf 126455045701766) (lf 112155286749224) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724033677) (lf 9150611991234194735176) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458690218) (lf 7969714092754625363980) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 918828892453732493) (lf 9060171830) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11215841098488869093392) (lf 918828887084318764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1035953265466703968) (lf 1744981) (lf 1744981)) (node (lf 8121032793) (lf 6789140490831622602772) (lf 8121032793) (lf 8121032793))) (node (node (lf 954862087049461892) (lf 1117010363385823239) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 14161600707) (lf 8043735278220454035508) (lf 14161600707) (lf 14161600707)) (node (lf 119311374647496) (lf 7305577260705321746440) (lf 119311374647496) (lf 119311374647496)) (node (lf 3457321) (lf 7674674279463350894614) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489084556) (lf 1035913683047727132) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259986953) (lf 918844280247222330) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 7231952413996934955016) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 6494001601647080685604) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 936845486496284720) (lf 11074117765)) (node (lf 31338833158153) (lf 963880277192015912) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214727) (lf 1117004865827766348) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 7453250294686092181516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 117656804573242) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869924) (lf 8412634126500250615852) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9002984002601856041108) (lf 1103490769484300296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 7305739396888977145876) (lf 3227907) (lf 3227907))) (node (node (lf 5972877333) (lf 136348502524000) (lf 5972877333) (lf 5972877333)) (node (lf 125907840311491) (lf 1053941275965521972) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245001371) (lf 5903651732698609958920) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 972859989864153110) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 8633995046589074866204) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 981902372551442490) (lf 114912455614601) (lf 114912455614601)) (node (lf 1099004218327990436) (lf 891787499989942280) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342687) (lf 7969822192339821985828) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2751537157) (lf 128651921014824) (lf 7674737355146901635140) (lf 2751537157)) (node (lf 15704883371) (lf 1053958868151468072) (lf 15704883371) (lf 15704883371)) (node (lf 1712209) (lf 1035944469373648980) (lf 1712209) (lf 1712209)) (node (lf 15906513073) (lf 891789699013197836) (lf 15906513073) (lf 15906513073))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 1035922479141093420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609976631495) (lf 134701181108260) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 999880488116797460) (lf 3326221) (lf 3326221))) (node (node (lf 5973155849) (lf 918820090991149084) (lf 5973155849) (lf 5973155849)) (node (lf 8412670172896167501956) (lf 109957605818422) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690034719) (lf 720650714149552136) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178821) (lf 7453250302382673575962) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 1026906483659112476) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 1117019159478976570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857387704518) (lf 6272559594774731063308) (lf 130857387704518) (lf 130857387704518)) (node (lf 3539303) (lf 7674638259462424887334) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 7969930279830390702118) (lf 548899)) (node (lf 56627600613411) (lf 1116987273641295912) (lf 56627600613411) (lf 56627600613411)) (node (lf 1495237412451287052) (lf 9150548940839411433544) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076604459) (lf 6051225687487578062860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 954862086109429812) (lf 999917871512141912) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 7379508371979579588652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 8634112172065223917654) (lf 6107586627) (lf 6107586627)) (node (lf 2040053) (lf 6125039689778361270292) (lf 2040053) (lf 2040053))) (node (node (lf 5704687637) (lf 1026937272333533268) (lf 5704687637) (lf 5704687637)) (node (lf 1450145) (lf 7896107282434980642868) (lf 1450145) (lf 1450145)) (node (lf 66526426865737) (lf 7453115184498247565320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 7453232285785140805654) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 9150359765465805717532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486466157489772093574) (lf 1026940568519524406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 7305793446681575456800) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 810733698323546123) (lf 8191264189316566958122) (lf 2483101701)) (node (lf 31338833174565) (lf 125351036895272) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 954875277631717452) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941739) (lf 7305649320498383061004) (lf 1941739) (lf 1941739))) (node (node (lf 385055) (lf 116553870131211) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 7527172396562072010796) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 1117019159478976608) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712106168) (lf 738671709728833556) (lf 16712106168) (lf 16712106168))) (node (node (lf 3691175955) (lf 119853210615819) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 8634031088580233429044) (lf 1613893) (lf 1613893)) (node (lf 136354006204616) (lf 5682272789415183171592) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391789) (lf 7453367393773962166294) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745221) (lf 109957605818426) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 828737105206640648) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 7969741127546529169444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 98959536488459) (lf 7453367412465659838520) (lf 13221798021)) (node (lf 57728186064937) (lf 1035937872303685672) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 7969786150348663422988) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 128649974464523) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112755220) (lf 8043735273822407524396) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775721031) (lf 1103472078591655956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 3825393673) (lf 1053967664244621323) (lf 3825393673) (lf 3825393673)) (node (lf 125908377215173) (lf 8634112153373526245428) (lf 125908377215173) (lf 125908377215173)) (node (lf 990912328639266970) (lf 7231817306008113594376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359031) (lf 7305631313796454940698) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 119853210615866) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273482311) (lf 7969930263337716285448) (lf 57731273482311) (lf 57731273482311)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 900814492534374444) (lf 909834883848290372) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 1026938369496236072) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 9150611997831264501844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973613744) (lf 972854492306014220) (lf 15973613744) (lf 15973613744))) (node (node (lf 10403094675) (lf 1117002666804314119) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 8634112148975479734316) (lf 66524279136309) (lf 66524279136309)) (node (lf 972895731106496662) (lf 1103490773510832196) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260687) (lf 6789122477532624715798) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 85768349745180) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 112156629106742) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913153249393488019486) (lf 6789140484234552836104) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162439) (lf 882790196339834906) (lf 3162439) (lf 3162439))) (node (node (lf 88253503491431971867082756) (lf 8486529180390187106332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314784459) (lf 8043699260418551283784) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071983720075411622) (lf 7305577262904345001996) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391851) (lf 7305739406784581795878) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8781623047872106397734) (lf 1335429)) (node (lf 56628540137507) (lf 954862082686615592) (lf 56628540137507) (lf 56628540137507)) (node (lf 130306155323595) (lf 8634058121173113978952) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630361895557480490) (lf 7453178237092054122508) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293082253) (lf 981883680853491723) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 810742497369554988) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1035947767908532314) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 1117009264881107028) (lf 117110136283283) (lf 117110136283283)) (node (lf 5033730115) (lf 8486403092794760036404) (lf 5033730115) (lf 5033730115)) (node (lf 6510288969) (lf 5534689829625983565832) (lf 6510288969) (lf 6510288969)) (node (lf 3195173) (lf 747680008495218710) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682651) (lf 810733701276532764) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933166964805) (lf 128649974775862) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913024067) (lf 6789194527430081380360) (lf 6913024067) (lf 6913024067)) (node (lf 3244369) (lf 7674737335355692335136) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 954848888546885643) (lf 7969822198936891752496) (lf 4630618117)) (node (lf 26940786663433) (lf 109955995090984) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 9150548943038434689100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941733) (lf 738667311682322444) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 9060483126) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 900814489917128748) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 9150639029324633423974) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 7453232284685629177876) (lf 1941725) (lf 1941725))) (node (node (lf 5838921751) (lf 1117012563415990362) (lf 5838921751) (lf 5838921751)) (node (lf 55531042086981) (lf 8634040095779488186420) (lf 55531042086981) (lf 55531042086981)) (node (lf 1558297154224275530) (lf 6493929528659879837704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 7674737329858134196246) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 8043681221830785957916) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 1117002666804314170) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603338648727339044) (lf 7969876220142187741192) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391835) (lf 7969759141945038684196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 109955994943499) (lf 7674737348549831868472) (lf 188423)) (node (lf 89464347826474012186542088) (lf 112156629106728) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14966989007) (lf 8634040113371674230868) (lf 14966989007) (lf 14966989007)) (node (lf 16040911055) (lf 7674674273965792755724) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 954873077803057163) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 9150539918246993887276) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529))) (node (node (lf 3825475605) (lf 1117019160485757030) (lf 3825475605) (lf 3825475605)) (node (lf 117111747289221) (lf 119852807700534) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 6125039683181291503624) (lf 14832853149) (lf 14832853149)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 8043744272225569259548) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 1117012562409111610) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61029808136231) (lf 972852293282758664) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 891802893152731172) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109960357789828) (lf 94567060471852) (lf 999906876395864132) (lf 109960357789828)) (node (lf 1351106279510458404) (lf 1026940568519524392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448525) (lf 981902372954128470) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 6789077440436839301140) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 112159246516300) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 981883680853508148) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 134703462809670) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 720658410730946582) (lf 3277079) (lf 3277079))) (node (node (lf 10470252690) (lf 1116978477548240924) (lf 10470252690) (lf 10470252690)) (node (lf 98531217821732469624815622) (lf 981901273039798326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967038159) (lf 7969732104954111623176) (lf 14967038159) (lf 14967038159)) (node (lf 3293511) (lf 7453223284083444187168) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 9150638988642703196188) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576194228418) (lf 7896161336625625464904) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500755017) (lf 8191020978444014092300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539307) (lf 8191183122324250886182) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 792726999885283370) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1053941275965161512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 1053952271081799752) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 6272613637970259607564) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 1053941277911760948) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 981879282806997036) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 9150612001129799385178) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 720657311219318804) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 117656804655190) (lf 117110136283269) (lf 117110136283269)) (node (lf 13624713411) (lf 8043699249423435006004) (lf 13624713411) (lf 13624713411)) (node (lf 136903762043093) (lf 6124985639985762959368) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 7969786155846221561878) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682637) (lf 9150395794262824747036) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874311) (lf 1117018059967332406) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369789635) (lf 7674638242969750470664) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 936836690403262496) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 85770967449628) (lf 882802290967740464) (lf 10000343173)) (node (lf 57727112241161) (lf 128649974464552) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 6789149493632830849036) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 136347495350283) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 7822338316140471222316) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1103469878763061256) (lf 119311307415701) (lf 119311307415701)) (node (lf 991329) (lf 6494019607249497178132) (lf 991329) (lf 991329))) (node (node (lf 14362534022) (lf 126452897726560) (lf 14362534022) (lf 14362534022)) (node (lf 97926681115943860034904068) (lf 8634058110177997701172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122610379350219) (lf 7674521149379438624776) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309873) (lf 7674755344256643710998) (lf 3309873) (lf 3309873))) (node (node (lf 10805813393) (lf 8633977032190565351452) (lf 10805813393) (lf 10805813393)) (node (lf 114912455614661) (lf 963886874261880890) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909316706469) (lf 7453376393276635529224) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 7453277329477995986980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 6442778635) (lf 7674755362948341383224) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 981901273039798312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 8486484175180238897236) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 7969876222341210996748) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 109957605818375) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296204436) (lf 8412697176895033917484) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441748167) (lf 134700912672800) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 8191264177221939052564) (lf 3178765) (lf 3178765))) (node (node (lf 5973155861) (lf 774704900767809564) (lf 5973155861) (lf 5973155861)) (node (lf 7822338331541218279556) (lf 918844280247222326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 995415378645057692) (lf 7305631303900850290696) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3506491) (lf 7969741122048971030554) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 136347495694394) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 5682263784414951669772) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408231) (lf 972867686445547556) (lf 3408231) (lf 3408231)))) (node (node (node (lf 221195) (lf 1116987274648551468) (lf 7969930297422576746566) (lf 221195)) (node (lf 97318390292645) (lf 125351037239336) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 9150566962934502342742) (lf 14027432081) (lf 14027432081)) (node (lf 1666396739890462770) (lf 8191029990041315360788) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 1053954470104891403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1116991671687888948) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 5682227753418909384712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 6789140491931134230550) (lf 3162395) (lf 3162395))) (node (node (lf 14631002258) (lf 7379472334386467536924) (lf 14631002258) (lf 14631002258)) (node (lf 118211393167559) (lf 1117009263874179126) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338129) (lf 6789149491433807593480) (lf 6510338129) (lf 6510338129)) (node (lf 3162443) (lf 6789149504627947126816) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565637) (lf 900814488306286632) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8486457146985404858440) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 6124994649384040972300) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309935) (lf 7969876236634862157862) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 891803992664358950) (lf 548869)) (node (lf 1026919682161262724) (lf 94564442800168) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495239061920104516) (lf 8412679177889687191624) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13282196222757367775272) (lf 7674521151578461880332) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 42334217674757) (lf 900818890580885556) (lf 1071967769371410506) (lf 42334217674757)) (node (lf 130304007577741) (lf 1117018059967332392) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 8486529212276024311894) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763))) (node (node (lf 3557007381) (lf 981901273039798283) (lf 3557007381) (lf 3557007381)) (node (lf 1414162721943142426) (lf 1116991671687921716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332425) (lf 6493884492663606050824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 6494001593950499291158) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 1053959967663112246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510288929) (lf 7969741112153366380552) (lf 6510288929) (lf 6510288929)) (node (lf 3391821) (lf 792721502327144480) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 9060139019) (lf 882798992432857130) (lf 1089541)) (node (lf 15436406918) (lf 116553870131240) (lf 15436406918) (lf 15436406918)) (node (lf 121510062301325) (lf 8634112164368642523208) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458493610) (lf 720652913172807692) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828892453707908) (lf 3892756491) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11215841098488869093392) (lf 954857684640153644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 1053967664244621408) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121032761) (lf 7231862348601457147924) (lf 8121032761) (lf 8121032761))) (node (node (lf 7822230220957683957892) (lf 1117010364392734806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15235342531) (lf 954862083492184116) (lf 15235342531) (lf 15235342531)) (node (lf 136354006221012) (lf 7674512142180183867400) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195179) (lf 7969822184643240591382) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 1116978477548355612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852101) (lf 954873077803057210) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442819) (lf 7305739390291907379208) (lf 15772442819) (lf 15772442819)) (node (lf 3539285) (lf 6789149506826970382372) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 972874283515314224) (lf 13221601413)) (node (lf 57728185999397) (lf 981894675969933352) (lf 57728185999397) (lf 57728185999397)) (node (lf 6375989323) (lf 8486529206778466173004) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493627121710) (lf 7969759128750899150860) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 5435957257) (lf 119852807700491) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112869908) (lf 8486421102795223040044) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 1103500665089097736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 7674674278363839266836) (lf 3260675) (lf 3260675))) (node (node (lf 2214780937) (lf 136347495694347) (lf 2214780937) (lf 2214780937)) (node (lf 125908377182403) (lf 1116991671688233012) (lf 125908377182403) (lf 125908377182403)) (node (lf 999920078253867210) (lf 6125012661583527231496) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473717) (lf 999881587628425238) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 117654187327546) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074083391570215076) (lf 7674755336560062316552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 828752498369429540) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899020805) (lf 136348502523944) (lf 7969885260326791331908) (lf 4899020805)) (node (lf 128654404575394) (lf 1117009263874179112) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750395977) (lf 1053958868151566420) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973843152) (lf 909804097522712588) (lf 15973843152) (lf 15973843152))) (node (node (lf 1812111379) (lf 1035937872303685643) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1053936877919010860) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1103483074916057126) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 693636812966674454) (lf 3162383) (lf 3162383))) (node (node (lf 10330573028833030750228) (lf 954848888546983964) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1630279) (lf 1026930672914726966) (lf 1630279) (lf 1630279)) (node (lf 53332690001951) (lf 6125057697579801018376) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195205) (lf 7674611231267590848538) (lf 3195205) (lf 3195205))) (node (node (lf 55528357437477) (lf 1035913683048071196) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 1117021358502264890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857387704486) (lf 6493920523659648335884) (lf 130857387704486) (lf 130857387704486)) (node (lf 3309929) (lf 7969786164642314584102) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8191291208715307974694) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 98959670804520) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495239061920055308) (lf 981894676372734024) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098570) (lf 6272586616372495335436) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 954862082686615563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 7527082324569524437036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 9150621006130030886998) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 6493974571253223391252) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 1035944471588290644) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416589985) (lf 8043681235024925491252) (lf 12416589985) (lf 12416589985)) (node (lf 5973385289) (lf 7674476113383164837896) (lf 5973385289) (lf 5973385289)) (node (lf 3178785) (lf 7674593214670058078230) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305586188) (lf 7379508363183486566428) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489704943750) (lf 1117012562409111606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3539277) (lf 7674728328156437577760) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630585349) (lf 85765531074571) (lf 909820590197129258) (lf 4630585349)) (node (lf 22542605918217) (lf 126450682740776) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 9150539935839179931724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726117) (lf 7453223273088327909388) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 117656804573238) (lf 647199) (lf 647199)) (node (lf 1450157) (lf 7822320301741961707564) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 1117021358502264928) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905573990584) (lf 6494001592850987663380) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5838659603) (lf 1026940568519524363) (lf 5838659603) (lf 5838659603)) (node (lf 46734412161093) (lf 9150539922645040398388) (lf 46734412161093) (lf 46734412161093)) (node (lf 1794139) (lf 5903633718300100444168) (lf 1794139) (lf 1794139)) (node (lf 3440941) (lf 7674728322658879438870) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 7527172387765978988572) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 1026930672914726970) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139264581) (lf 7305793433487435923464) (lf 57731139264581) (lf 57731139264581)) (node (lf 3490135) (lf 747687705076613156) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 9060139048) (lf 7674728341350577111096) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 1053952271081603112) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 9150639015030982262860) (lf 7449862223) (lf 7449862223)) (node (lf 1958123) (lf 792710507210866700) (lf 1958123) (lf 1958123))) (node (node (lf 9731940489) (lf 136348502523962) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 954857685445673004) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1103489670777962516) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 7674728321559367811092) (lf 3547567) (lf 3547567))) (node (node (lf 5972877321) (lf 1117018060974129252) (lf 5972877321) (lf 5972877321)) (node (lf 117111478853765) (lf 9150620987438333214772) (lf 117111478853765) (lf 117111478853765)) (node (lf 999919527894007962) (lf 7305604282303086018568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408183) (lf 7674566195271317061658) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 8486457122796149047324) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 1026940568519524410) (lf 119311039013001) (lf 119311039013001)) (node (lf 61029942616135) (lf 8191291192222633558024) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 882795693897973796) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79174032212100) (lf 918828891043889196) (lf 7969930296323065118788) (lf 79174032212100)) (node (lf 26941055131661) (lf 1035945568885194792) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 8634112170965712289876) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15839396016) (lf 5903633724897170210836) (lf 15839396016) (lf 15839396016))) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 9150620983040286703660) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962077846) (lf 1103500669115629636) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3293455) (lf 7305631311597431685142) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 1026906483658653724) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 1026932871938015286) (lf 56630687883331) (lf 56630687883331)) (node (lf 12913148743045081579550) (lf 7305649318299359805448) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211591) (lf 6125057710773940551712) (lf 3211591) (lf 3211591))) (node (node (lf 88255274378863047984037892) (lf 8634103132980131954716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 918844281589432392) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 7453313359374526644262) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 999890383721447462) (lf 1597573)) (node (lf 56628540203047) (lf 981883680853491752) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 9150566955237920948296) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164155175485482) (lf 7674539165976971395084) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112710479126669) (lf 98965106982964) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 8633886968994110799916) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1053962166686449754) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7453205263087864905748) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 1117009263874179083) (lf 99516339626117) (lf 99516339626117)) (node (lf 6644342851) (lf 8633977045384704884788) (lf 6644342851) (lf 6644342851)) (node (lf 8120967257) (lf 5682263782215928414216) (lf 8120967257) (lf 8120967257)) (node (lf 3227941) (lf 6494019608349008805910) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 8412526031313100505116) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 136347495694390) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913024035) (lf 7231916385199915925512) (lf 6913024035) (lf 6913024035)) (node (lf 3260753) (lf 7969885240535582031904) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 828759095439196208) (lf 4630683653)) (node (lf 57727649128487) (lf 119852807700520) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 981896875395989580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941709) (lf 8781388846397831544844) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 6442893323) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 8412616112101741101100) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 1103458883646619656) (lf 121510330785989) (lf 121510330785989)) (node (lf 16376496348) (lf 7969741118750436147220) (lf 16376496348) (lf 16376496348))) (node (node (lf 84023517546408279781031942) (lf 1117012562409111563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926090784102505085681668) (lf 9150548929844295155764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1558297154224275482) (lf 6789077433839769534472) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 7969885235038023893014) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 900805693824106524) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 112156629106746) (lf 57729796874249) (lf 57729796874249)) (node (lf 13134550210374361710628) (lf 8191237149027105013768) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440987) (lf 8191120070829955956772) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 116557292929064) (lf 7969885253729721565240) (lf 319495)) (node (lf 1400875) (lf 1026932871938015272) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 9150548947436481200212) (lf 16040730831) (lf 16040730831)) (node (lf 1958095) (lf 7969822179145682452492) (lf 1958095) (lf 1958095))) (node (node (lf 10805715081) (lf 963880280480464968) (lf 10805715081) (lf 10805715081)) (node (lf 1098979476296319140) (lf 963864884700430380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 1103500666028621846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 7969885233938512265236) (lf 3227913) (lf 3227913))) (node (node (lf 5972959253) (lf 1117019159478976523) (lf 5972959253) (lf 5972959253)) (node (lf 125907840311429) (lf 6442926134) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 6493974564656153624584) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 6789149501329412243482) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 963856088607408156) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 125351037239354) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108203214782563847118798918) (lf 999873891047030792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 7969930278730879074340) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576454) (lf 94564442800139) (lf 7969903275824812474438) (lf 109960827576454)) (node (lf 1351106279510458380) (lf 1035947767908483112) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448521) (lf 8412697199984778100822) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 7305586274501646270484) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 98962489393204) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 134704670769240) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 6125057705276382412822) (lf 3408153) (lf 3408153))) (node (node (lf 119857237680274) (lf 6641602571436743295004) (lf 119857237680274) (lf 119857237680274)) (node (lf 98531217821735768226848774) (lf 116554675683382) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610177982670) (lf 738665112659066888) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342663) (lf 7969732118148251156512) (lf 3342663) (lf 3342663))) (node (node (lf 125906229436579) (lf 810742494416699432) (lf 125906229436579) (lf 125906229436579)) (node (lf 1053962173398221003) (lf 8043735289215570313288) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500754985) (lf 666609717644263436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162479) (lf 828753597881057318) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 7231952432688632627242) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1116991671687872552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849485) (lf 1117002666804510792) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411765419) (lf 7231844329804901122060) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774704907479523460) (lf 1053941275965161483) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 94564442882092) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 6125057704176870785044) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 117654187327499) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14161584323) (lf 918833286473154612) (lf 14161584323) (lf 14161584323)) (node (lf 136903762043081) (lf 6493920521460625080328) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309863) (lf 792716004769005590) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 900805692213346332) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 1053968763756265526) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789603) (lf 7969786148149640167432) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 972865487422292000) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 85768349646859) (lf 7674737344151785357360) (lf 11074084997)) (node (lf 31339370061861) (lf 136347495383080) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465223) (lf 1026932871938179148) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 7453232280287582666764) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 109960223064122) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1103472077786349576) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))) (node (node (lf 2214780949) (lf 126450683084811) (lf 2214780949) (lf 2214780949)) (node (lf 117111478853827) (lf 9150566944242804670516) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610379350171) (lf 7969669054559328321544) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326257) (lf 909809595080851478) (lf 3326257) (lf 3326257))) (node (node (lf 10805805200) (lf 9150485866255372320796) (lf 10805805200) (lf 10805805200)) (node (lf 119310502125765) (lf 116554675683386) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497435301) (lf 7674737322161552801800) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162463) (lf 7674638258362913259556) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 125353386082344) (lf 7969930289725995352120) (lf 1368199)) (node (lf 129204227498147) (lf 116554675683368) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 8634058127770183745620) (lf 14966972615) (lf 14966972615)) (node (lf 16040960209) (lf 882782499758440460) (lf 16040960209) (lf 16040960209))) (node (node (lf 14027071633) (lf 109960223260744) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 8486484153190006341676) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 1103475378200330276) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 7969930269934786052116) (lf 3195149) (lf 3195149))) (node (node (lf 3825475593) (lf 810733698323644444) (lf 3825475593) (lf 3825475593)) (node (lf 8412634141899923931268) (lf 954873077803057206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 7674566185375712411656) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 6494019610548032061466) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 981870487116922908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1035953265466703930) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 6789167522324991524902) (lf 3424615) (lf 3424615)))) (node (node (node (lf 352267) (lf 98965106638900) (lf 936857581124190278) (lf 352267)) (node (lf 95119232770189) (lf 126450683084840) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 1026938369496318038) (lf 14027399313) (lf 14027399313)) (node (lf 2007267) (lf 675621314945531924) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 16644513972) (lf 900818886352912436) (lf 16644513972) (lf 16644513972)) (node (lf 6510288983) (lf 5903588682303826657288) (lf 6510288983) (lf 6510288983)) (node (lf 3244315) (lf 7453223278585886048278) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 981902372551442486) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332689952801) (lf 7231871349203642138632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 7453232291282698944544) (lf 3195211) (lf 3195211))) (node (node (lf 125906229436549) (lf 918828887084204072) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 8634031099575349706824) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731139051561) (lf 6272568601973985820684) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342703) (lf 8191237165519779430438) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286731) (lf 3473779) (lf 909818391173873702) (lf 286731)) (node (lf 8412526040113556504708) (lf 1026915279751708712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12248998395249496195084) (lf 8486466154184659615816) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13282196222757233557544) (lf 7969669056758351577100) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 42334217805837) (lf 900818886352863243) (lf 972891875701358672) (lf 42334217805837)) (node (lf 130303739076749) (lf 1117019159478976552) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 8634103164865969160278) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 7969687075554907602964) (lf 1728691) (lf 1728691))) (node (node (lf 5704491029) (lf 116557293027412) (lf 5704491029) (lf 5704491029)) (node (lf 1515697) (lf 7527172400960118521908) (lf 1515697) (lf 1515697)) (node (lf 66526963769429) (lf 6789032397843495747592) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473693) (lf 6789149499130388987926) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635348) (lf 8486276978811053899804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486430125394151096454) (lf 1117010363385823286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510223393) (lf 8191102041038283653128) (lf 6510223393) (lf 6510223393)) (node (lf 3440973) (lf 7674674284960909033504) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 891806191687614506) (lf 872488965)) (node (lf 126455045701766) (lf 119852807667752) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 9150620998433449492552) (lf 130306155323533) (lf 130306155323533)) (node (lf 1062978719843958954) (lf 6125057699778824273932) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 139275) (lf 109960223064118) (lf 139275) (lf 139275)) (node (lf 1369121227842879504) (lf 94564442914860) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972254741) (lf 1117018059967332448) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543862660726840) (lf 7453223277486374420500) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 954862087519248516) (lf 1117010363385823243) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14161633475) (lf 8412670159695316156468) (lf 14161633475) (lf 14161633475)) (node (lf 1117012018962530504) (lf 7969660047360073564168) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3309867) (lf 828744801788035094) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489035404) (lf 900805692213379100) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729796874309) (lf 963880277192015930) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772442787) (lf 7674674271766769500168) (lf 15772442787) (lf 15772442787)) (node (lf 3359063) (lf 7453232293481722200100) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 999895881279586352) (lf 11074183301)) (node (lf 57727112224777) (lf 109957605818408) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 1648378493358686254) (lf 765688909446594572) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288604689) (lf 125351036928011) (lf 3288604689) (lf 3288604689)) (node (lf 11363446580124630417428) (lf 9150503889449974857772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002018649834291348) (lf 134699302060040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163))) (node (node (lf 3825475607) (lf 1035953267681312868) (lf 3825475607) (lf 3825475607)) (node (lf 117111747322053) (lf 8634103146174271488052) (lf 117111747322053) (lf 117111747322053)) (node (lf 999920078253867162) (lf 6272586614173472079880) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506485) (lf 6051252716781923729434) (lf 3506485) (lf 3506485))) (node (node (lf 6644129827) (lf 8043735265026314502172) (lf 6644129827) (lf 6644129827)) (node (lf 119311039013061) (lf 1026938369496236090) (lf 119311039013061) (lf 119311039013061)) (node (lf 1099008066820014244) (lf 7969903241739952013320) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440993) (lf 7305793448880598712356) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899086345) (lf 810742494416699403) (lf 891820485338775620) (lf 4899086345)) (node (lf 15704875170) (lf 981902372551442472) (lf 15704875170) (lf 15704875170)) (node (lf 101553310987325458780586000) (lf 1117009263874277460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973843120) (lf 8781559983183671934988) (lf 15973843120) (lf 15973843120))) (node (node (lf 1812127763) (lf 1053952273028038728) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813353) (lf 1116987273641721900) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917878962176198) (lf 1103500667370799146) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028832359645192) (lf 963856087935942684) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 56629748359235) (lf 1053952271081603126) (lf 56629748359235) (lf 56629748359235)) (node (lf 105784551419033653416149022) (lf 6272631650169745866760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227973) (lf 7453277323980437848090) (lf 3227973) (lf 3227973))) (node (node (lf 55528894308389) (lf 1053928081825988636) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206509478091) (lf 7822338331533634011208) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008761233574) (lf 6789068428839538032652) (lf 127008761233574) (lf 127008761233574)) (node (lf 3342697) (lf 792724800862027814) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 936839988938145830) (lf 1106053)) (node (lf 56628003282983) (lf 900818886352863272) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 8412697192288196706376) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 7231817308207136849932) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86321394720901) (lf 963869285364187188) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 7822230229749414133804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 9150639020528540401750) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 6789122476433113088020) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626131) (lf 1035944469373550603) (lf 99516339626131) (lf 99516339626131)) (node (lf 12349472928) (lf 900818887963639860) (lf 12349472928) (lf 12349472928)) (node (lf 8120901717) (lf 7969624018563054534664) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 7969741119849947774998) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 7822230220953321111580) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 125351037239350) (lf 1646665) (lf 1646665)) (node (lf 7181475939) (lf 7969759126551875895304) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 7969876233336327274528) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 85765799510027) (lf 936842187961401386) (lf 1409392645)) (node (lf 57727112241189) (lf 128649974431784) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 963882476886474828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7674584201973245181964) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 117653515976715) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 7896107278036934131756) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522401300) (lf 9150621013826612281444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007277) (lf 6789149498030877360148) (lf 2007277) (lf 2007277))) (node (node (lf 3691241495) (lf 1035947767908483083) (lf 3691241495) (lf 3691241495)) (node (lf 55530505183301) (lf 8043744285419708792884) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909905947) (lf 6051207670890045292552) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457325) (lf 7969876227838769135638) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 7822320292945868685340) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 1035937872303685690) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139018789) (lf 7453367386077380771848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539287) (lf 7453250307880231714852) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 3892641803) (lf 7969876246530466807864) (lf 1105927)) (node (lf 57728185999369) (lf 1117002666804314152) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027448523) (lf 963886874932985940) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 7231952416195958210572) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715085) (lf 136347495383051) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 8412670155297269645356) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1103500665894404116) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707))) (node (node (lf 5973155863) (lf 1117018059967332363) (lf 5973155863) (lf 5973155863)) (node (lf 125907571875973) (lf 9150639001836842729524) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853205) (lf 7969687068957837836296) (lf 14832853205) (lf 14832853205)) (node (lf 3506487) (lf 7969714100451206758426) (lf 3506487) (lf 3506487))) (node (node (lf 12013838499) (lf 8634031075386093895708) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819716) (lf 1035947767908483130) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61029942616103) (lf 936823496263729160) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 7674737337554715590692) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900799099506311300) (lf 918828887084204043) (lf 936856481612562500) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1117010363385823272) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 9150621005030519259220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974947) (lf 6124994653782087483412) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1117002666804314123) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 9150638997438796218412) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 134703328591940) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326223) (lf 7674566193072293806102) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 1035913683047612444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 1117004865827602486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967070935) (lf 7453223270889304653832) (lf 14967070935) (lf 14967070935)) (node (lf 3227975) (lf 6272631663363885400096) (lf 3227975) (lf 3227975))) (node (node (lf 88255274414891845003001860) (lf 9150611967044938924060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129207314768067) (lf 8412634141893413404744) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731273498697) (lf 7674512144379207122956) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 7674674288259443916838) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 7453277332776530870314) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 98962489376808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 1026930672914923592) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407546245323) (lf 7969687071156861091852) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552868493) (lf 1026919677798285323) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1117012562409160794) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 981902375571374166) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033746499) (lf 9150485879449511854132) (lf 5033746499) (lf 5033746499)) (node (lf 8120901705) (lf 5903624711100845686792) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 6789167513528898502678) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 8486313007608072929308) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 1035953265466703926) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3293521) (lf 891800694129475616) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 963856087935844363) (lf 7305793455477668479024) (lf 4630814725)) (node (lf 31338833174537) (lf 6442926120) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898083468) (lf 8412697194487219961932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941677) (lf 6272640659568023879692) (lf 1941677) (lf 1941677))) (node (node (lf 13825605766) (lf 126452897726518) (lf 13825605766) (lf 13825605766)) (node (lf 3959857203) (lf 8633977040986658373676) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 1103463281693196296) (lf 121510599237829) (lf 121510599237829)) (node (lf 1958111) (lf 8191102047635353419796) (lf 1958111) (lf 1958111))) (node (node (lf 10134634630) (lf 125353386082400) (lf 10134634630) (lf 10134634630)) (node (lf 97926681079912863791333380) (lf 981883681256456244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1558297154224209946) (lf 7231799291609604079624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 891795196571336726) (lf 3211569) (lf 3211569))) (node (node (lf 6509830173) (lf 8412616103305648078876) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745161) (lf 1053954470104891450) (lf 57730333745161) (lf 57730333745161)) (node (lf 1603336999258325028) (lf 882780300735184904) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 765702103586127908) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 117656804573224) (lf 891813888269008952) (lf 581639)) (node (lf 58826892337187) (lf 1117004865827602472) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 981901273442500692) (lf 13893198023) (lf 13893198023)) (node (lf 16040943847) (lf 7305793435686459179020) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 981894678989979720) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319124) (lf 9150548925446248644652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215052822) (lf 1103483074513403936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293449) (lf 891794097059708948) (lf 3293449) (lf 3293449))) (node (node (lf 3825377289) (lf 1117021359509012586) (lf 3825377289) (lf 3825377289)) (node (lf 125908377182341) (lf 125351036928054) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832803997) (lf 6789122469836043321352) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 7453232287984164061210) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 8412679153700431380508) (lf 15235080355) (lf 15235080355)) (node (lf 972891882211819656) (lf 126450683084858) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 108203214782563847118798886) (lf 1071931485487693832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539301) (lf 936838889426518052) (lf 3539301) (lf 3539301)))) (node (node (node (lf 109960827576452) (lf 1026915279751708683) (lf 909835983359918150) (lf 109960827576452)) (node (lf 1351104630041640972) (lf 1053962166686400552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432137) (lf 8486484176279750525014) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1035940073541779532) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 1026919677798301748) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 5460866824533992112136) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 6272631657866327261206) (lf 3490073) (lf 3490073))) (node (node (lf 14631010459) (lf 774704901438930972) (lf 14631010459) (lf 14631010459)) (node (lf 98531217821735768159698950) (lf 1035944469373550646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690018385) (lf 6272640657369000624136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408201) (lf 738678306798600224) (lf 3408201) (lf 3408201))) (node (node (lf 99517413499013) (lf 94561624227880) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173263995074) (lf 954873078608461896) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 57731273269289) (lf 8781316788803793485836) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244399) (lf 8781478932684030279718) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 7453313361573549899818) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 3892756520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 8486529204579442917448) (lf 130305886871693) (lf 130305886871693)) (node (lf 129207851638955) (lf 7305631306099873546252) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 918820095555379332) (lf 1116991672695062580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 1116987273641377836) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 6272631656766815633428) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 1035945571099918422) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 8633995059783214399540) (lf 15235326147) (lf 15235326147)) (node (lf 136903762026697) (lf 6789068426640514777096) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 7231952421693516349462) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 85768349859868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745223) (lf 1117019159478976566) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772475619) (lf 8191147077034557440008) (lf 15772475619) (lf 15772475619)) (node (lf 3424597) (lf 999887085186564128) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 1035913685262712860) (lf 7969885249331675054128) (lf 13221568645)) (node (lf 26940786647049) (lf 918844280247222312) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1035940071327137868) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 747674510937079820) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 116557292929082) (lf 3288473613) (lf 3288473613)) (node (lf 98968060313746) (lf 8043699245025388494892) (lf 98968060313746) (lf 98968060313746)) (node (lf 9003002018649834406084) (lf 1103478674856214536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 7969786154746709934100) (lf 3187075) (lf 3187075))) (node (node (lf 1543675913) (lf 128651921014880) (lf 1543675913) (lf 1543675913)) (node (lf 125907571876035) (lf 1026919677798645812) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610245066955) (lf 8191029983444245594120) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 7969930271034297679894) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 918820092333621276) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1053958868151468090) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008066820260036) (lf 7969885227341442498568) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277151) (lf 7969786163542802956324) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 125351036780555) (lf 936849884542795832) (lf 1630343)) (node (lf 11544125602) (lf 1026937269984591912) (lf 11544125602) (lf 11544125602)) (node (lf 16040714439) (lf 9150566961834990714964) (lf 16040714439) (lf 16040714439)) (node (lf 16040960177) (lf 7674737324360576057356) (lf 16040960177) (lf 16040960177))) (node (node (lf 14027202705) (lf 109957605818379) (lf 14027202705) (lf 14027202705)) (node (lf 11437512781245968695334) (lf 9150566939844758159404) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881943) (lf 1103483074781839396) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 936830093333495828) (lf 3244301) (lf 3244301))) (node (node (lf 5972959241) (lf 85765531172892) (lf 5972959241) (lf 5972959241)) (node (lf 8412670170696942895236) (lf 963880277192015926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690034775) (lf 7969714090555602108424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7231889373497756303386) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 8412697168098940895260) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1053967664244621370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 7453250308979743342630) (lf 3457383) (lf 3457383)))) (node (node (node (lf 614411) (lf 98959670804491) (lf 8191327255104513048646) (lf 614411)) (node (lf 130303739125901) (lf 128649974775848) (lf 130303739125901) (lf 130303739125901)) (node (lf 941365585509941392) (lf 1035945568885276758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007251) (lf 6051225691885624573972) (lf 2007251) (lf 2007251))) (node (node (lf 3556941843) (lf 963886877550231636) (lf 3556941843) (lf 3556941843)) (node (lf 172627285393450) (lf 981883680853540916) (lf 172627285393450) (lf 172627285393450)) (node (lf 66526426882121) (lf 6051162634893771505672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 7969732112650693017622) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023060679) (lf 117654187327542) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338081) (lf 7305658325498614562824) (lf 6510338081) (lf 6510338081)) (node (lf 3244363) (lf 7674593220167616217120) (lf 3244363) (lf 3244363))) (node (node (lf 810742502000967812) (lf 954857684640038952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921869) (lf 9150539933640156676168) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 6493929530858903093260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 882796793409601574) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p32657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20743954703903a1c0a361c80d0d851c5640687148dcb206437246bd90321af23bdc8190fe91d8640c877a8ebb1d843ae47498ec21d22399c7610e651c2e3b0870a8df31d8437c47c98f961f223dcc7cb0f711eb63e587ac8f471f2c3d1478b8f961e2a3bcc7cb0ef11c263e587088fdf1ffc3f747df8ffe1f7a3c4c7ff0f111f4e3ff87d28d8b207c36241c9903e07223f4c81f0fd11f6640f87d88ebf1d7c3fe47e78ebe1f9a3e1c75f0f851e663af87988f831f043fd47e58f821f923dfc7f90f7d1c3e3fc870e8d83206c360476590361d92389c81b0e2519ee405867a9003202433d4711900e19ea362c8010cf5072638881c8801b1b1400646c38d860032360c6c100191af635e800ca343193413350cf808e433a2e0c68d0b810b6634882d884470174111422580ba0892260c68f09810e1e02f83868277016c09d407580b201d209cc05b027116fe34685be8b8f1a342e345c38d1a170a2e2c68d0b89131e34784c689871a3c26144bf8d1e12fa262c68f098901c602c807085af1a4416b42db8d220b6a16ac69105a90e2602f83888717017c1c5438580be0e1285ec321217942a601e90a880df00fc037422780ba089a8cfc5a50045467631786b4a33709dc8ccc7450e5f1ffc39751978c5619b28cac17d0379464e10191918c721ad2354c51d0d5110b631e842c871b017c1c647818ebe1e028c7c6db0df7206437d518d80f202fc13880310111462e0e582028dd711742f540af8dd602ba897c03900b244ba8c4c03d215d461e01e90d0a30b037c8c1c453016d1c5e38b808c80ef00fc03b5181873a11a28bfc76b0da145f640187da843b0874057477d90361df28bdc2af016d45e606d81bca2ef15ec2b4517580ba02da8b9c027011945c6028839d06e11b5636a880d0e720aa2374c6e9015d45be3c784688dd31ba48a1806a8ddf1bbc057516d897614aa853c57d214d45ae8a187928dcb1b94057420984120862401c81d100619ea8b4c0472175459e211847ea26b15f4236421da26a0872898c00d015e44c436047278f821c9a8b2c05b09be04e23b3c80d0ecd458e0e6828c8eeb1d7c3ba5113a226452238bc717015d45860e681fe8dcf1b9c05750a7815e11b485386e4a2bf1a7c17e515d81d204da8add1430dbd4566244855f0a691d0640e87408eab20743aa475180b200ec3a8514b80b2452a8abc7990ebe1b8a89bc0d1050244da363c6c70f3145568a98b2b020e26628a9c1050216273a391c7ff0e45454614081a68f6720743d946ed8dda02ba3cec81d0f39453e15b82c4a29b0adc180514b81ae01b28a4c2b70585451e1879123819e448a8a2c455016d1b2606686c8826f016c09b5141856e450238dc80d0e35450e40686d48de3014c05786f102694506161910d06011d4e40f87528e831d0416146dd90361b7289ec5b3225b19ec89687cca26f010c04e472590361c9289ad1370e351c7602a913c8e2f1b9440c86da8d9300e404e46c7815e1b2437746bf8e2e1c7435f86c70da21dcc89a513f8dd202ba89ad13500d51dbe406876ea27b071410c513b862e134c1bb513981120a8c36e881b0e6d01b601d806c8de31bc489bc80d0dd10a9e05786ed054e1cee363873aa26b00141b85123832e448a110c05d04411bfe3fc86fea2670734133476b90321daa898c81b0dcd44be066806ca25b207c400512b8d8e1c723f5c81d0fd5082638e80af0d8e1bb2100c20100260822894c3cb00e5449e078817aa24b0a8c057873510321b92891c0410139448602e81cb044101ce02c8072a23f005488ec02103fd0f2601f83c88ea3035403643478d1e0d1c2aa84be8d9b1b343a8510da21a1d4a88dc1d503ae1a22870c55921c11ebe3a890df0d9a1eba88cc68b0a3e1aa288bc095086d44560b68186a2272044888c81d0e81443e86080228e97207c3a5510d903e1cfa885c4850955442624190dea20f04cc1705105856a084416f4805900a19ea881c47b0cd11ec6382879f90261e7a37bc0f70d111aae34586aa8d971b2c37b46cf8d9e1ec429951018d161aac87fc3070cd543f629a830121f71ee43e5875aa1f31e6c87bc81f0f6143d634586a8a1e714d4878c67b0f6a204c40250ef8f361e9e40f87a6a1db438c34450eb858a43a6382874390261d0a873c2b1016d43962448534a1c7007400f85a8a1c306ec04a81a2a1bf1a7427e813309a9437633e909ca1b7155431c83510859436634685bf0d6612fa86bc48309514356008801f06b5434e27284e301f5434602c80d700d9433e16880ed0239429619090a4a19b115c19083f8a197432c6e5839b1b7d432e8628dcf073e36f2864c11d003a0812152c2a50e2e206439a50c7816606f2862c3b10732370a379c7710ff21bca861c0b5004543060e790bf83a21a2285ec05f08ae0e1285dc2d3023942e633290b788c202da85ac68309d142ce2298574a16303540de50af81aa42b602c806c80df035402c83cb00dd1ef640c87bca15703a408f46ad8d161ab2854c05901ae01c2853c8190f1d429622b83f0a147016422883c3070d0f2602c80d9079201ba850c44f07e1427e0fe81f5004542762ac86b4a137074c12f47cf903a1f3a84cc3dd0a71425e07c8174a12b1a0c11085e6a127124c24a8022844f074c11350918abe423e2448532a11b42345af851116fd423627d84ff16c5) (ReplayFast.packedGroup 6 0x3a2c68b8233060e3a32883c69d220d4b1624184f909554b0e7458d1704763a6a960c1e304b24afe1ee8faea57b163c12c83dd0c254aee242850902164ae625592b7858a4ad63a487a4a56712442a552b18d66068a957c259255b0f747b152ab89124262954c259060a183c953c7ef0eb14a963e985b0a547079492c52a1892e15bc2a6529f8d9a205a94ec6910d6938560c2817f1c29388e0c18e22a53701140504a5194be29441978a40a5331d4c17f41d983b2076c34452978396088a94ac3f307f24a4e2a89250a52301fc22286e4a51f09349438ff49b9b15e42c18dcca51b036c05b504fa09e0ea482e528b88be0e2a13dc27b2513073412f5287a50e368411b8fe6a50f092c11882491b1149fe02d927ea50b163c2db528387fe0ff46f452818b1a16445cc527f80be13b293ec45f0d713ce606e80cf1bdd3c2679b8f390b9e3c2293dc4dd064a1ae42ee8386a4f314c41ef527787660ea47975275808e048a939c5e1044549c637f86e1011545ae8b58468a4df03dc0bd46c18d821b4a936c04b004549ae155863d012e0a32934c293038609ac12d5267889617341b852658166088c0098070a4c71384930c0f10271497e22e838aa497115c9254e7b9cf239ec26e8e74a44f021c206922703150a16142925d81a2028292dc5590136069a92cc58d0b65495e24184f3095549563ec87cca4a71f3c2d9513d8b1a44f2928c4970a8d049e07581728243049c0088120a49f124425f524d8c561ad2925c321070d49262d892478f961fb21b1c6330cd907ce2ce81f30b810d661ac801506c5491606980a0a4870c6c1ad52418e920b0a91fc6850b8948f62a78491098148ee3ce87cf0b6219d425452398922131291bc351098948d61a5922f891e130a18ec6830b8216fc025831d06b548b624784c09c271fa4394495586a217124a8c5990c4125263f48782927b01ec03f9229090a1ed43cf84aa925f1d943c8490f8b3a166c01148f989221512472c11905b10c0e181893c919304340c548278e6609da308c2ad0cd10c0e472882700f601fc03c807d0c22254432686b90aba232418187590eb648bc3dc8537125e15c429e853b21ce02dc70980d30cd1184635d89550d16239430886b490830adc18246118c221fc43dc807b00fe48b44879229125e154c2a88841129223e2308c6bb12aa239430886ab060e199a916c07b00fe01f42a785550aae24bc47c88411292184430986b90cea19dc2ae90fd1191252603d807f00f21fcc3f8870b0f1606242c3840891cb01fc03c922d0c6a18cc3f888f912921e2c204840b08ca0ccc472890f0d7644644aa5233839a0982918c07f00fa48aa917d22f0d16255435d893c8c2301fc03e863f0c9a1842917c7ef0d6a48b603f807d0c6618ac4a489512457163c30946118c222542914c4850a71489e3c48706a44b01543b9876f225644fc0038218a44701fc22386e4a443033c05b521f802207fa90ec5510a95486e18c83bd070945f68be85d6a433011404f521785a6011c10252158dba1db2909c24d062e0e8c908c37122ff45fc03546f381ba460a09ac05309a6201c37981349e333c741d18f18a41f1a443468204a41b00b4061824d075e01aa905c59f0c41482601c809ea40f03c409b520581e205ca901c5cd0c85480607b8172a3ff080410182bb05ad46fe18c84e5237d47f60608033080602328e0c62d238147ee0b9817701f215128fcc3cd00e9467e2d3919ea3ef177434445a98b521a228fac55523e71a3c35a51f18aae1ad28f7c32506461a228f6c451070d47ae3ee87b50a6547a632a86b8842f1c6c10b51e788ba0e328f2c43f0dc9478e8ad808aa3c318bc31351df8cb21ae28eec13723b7004485651d98b3216fa312c62b0c9a18928ebc05b016d198e33186b4a3ab0a6c89f51d38c6a42728e8c11f024e03b416a43478a32123c1a351cf8b06119a8e6c31106dd472e32780b6a39318d435a51c780b645128e2c21900160dc28e1c2950b9e190a8e0c5990c4d46fe22e8384a37b0adc17f51bb8806022a8dcc451070946de228847e833b034c0ce8425013d1b5636a806aa36b0c641ad51b380420d7238cd0c104050dce34586b4854b0a542e782a504310ce610c87190e3e1d943ba87e706720dcc27b86028c8b1f0432251b186320e328d7c5550d6946b68a1806aa357117c18c8386a3531b1439f51a78ba246961888370a34711441c6518188ee19b28b9c78f08cd45c61a4863921ba16fa89dc7ad100144e6366867aa26b03740de50c9863e0c74344428780860a1c21580a0a18b0a1c35a481f83621b9240ec2c305be206e3a5873e903300ec856480d852a08a405f803104e22032409c0dd08fd203603c91388e2f01e438b420980aa082210ec0550439202e06591808d7f015c35f4809887e44d2403c445227520162ac81bc8fff155c0de47fd808e43223fdc43d22e11fe603c91728feb0ecc862406b80a201aa10bc055042d023603c808c84b701f412d416f80f605ba1b9c05706e50dc602b8370811301e404443e180fe0f821b7c05706dd0dde02b837686eb015c1ba421b80aa086a10fc055043d086602a8218826b014c09a43df80fe0f7a1f1c07f07c5022e03c808a87cb01fc1f246a98d161aa2036c05b00d91f7640988048fa3204c3ee47ab90261eaa3e5c8130fa11e1640e87848e57)) (q (ReplayFast.packedGroup 6 0x2d4058863508fd208602d80591a7e37546cf823526a51f269a188488f8b017402d8059002e003c6c38f11029604fc7f98eb705f6048a2c4c5890d6916a61148da08b13003c00c86390c7a081a1b3d111058903fe0a281511ced019e02f805d0ca217a2032c6ab00be016c2d482fb117e2144032806701fe146c9a98f33042b0e8c7a040ff9092017c00b800f10aa048c0858ed307463b7a033c85100be017402d80590036003c6de8dcf1a76360c1ca93530ba236c428d886126960d7a032c6ab0b520bec45f884910a202d40588059002e003c23f821b0c6a199c328886100ca03fc28d88550246019c109c10b1a5103fe02f805b00b2215c9a9836b1a71019e424805f00ba016400b800f10aa048c0858d230ba2346a032c8bf016a02c42d486ab08fe18d4278821b0cce1944430864d10c6164431f885110b20bec03283a3075e17bc42e8067028a04fc9a985890a361f1442a879d095d019e42484f100be016c00b800f1e520d4429188550246042c73d406580ca019c426869b05f6212441084f100be016c0278017001e1f2410a82130fc23c6479b82a906d60d9c39c88570d86146c07f81231cf91f8617d8017001e051409f93530a36048c1848e9a8f93017402d8f130bae05143e487e0917f1aac2d482fb05ca1a2c05a80b100ba016c45f847f043618d4333863f0c9a19444618069114e221447188e7056a084434d8591122e3c4c7f385d7027e08fc97987da922f02c402e805b049a3c140a286b5100a1f1a461c0b5016211fc31a821b0cce1a2c02e805b00b2005c0078d71122e229c44288c31a6204cc46a851b11a2048c0858d1a9ae3016435b8dd4922f017c02e8059118635fc1ca88711af9230e02c82350d6e367a45fc05d00b2003c00c8d71040a07fc9a588bf1b9e360c11a82ad1b3522fe02e805b00d2229c4718211201e3c3412681451fc60c347bf487188421ad23d7c2351ad116a635584f10d52147c2d483c70f5e4d1c42b47af85f61eba41acd53046a35523e3c23b049a3de23d7c6a905ca086c3e387af002e003c091805b00b2246c48388b3112a042c0998e711a26093473e47af906a005c0078123117e1ebc0858870917f077c02e80591d3a08b41178d28906b20d43d7c87d111e222c440813305721a7424187af05c120d645f883511464d0c4614835836a005c0078123056e452439f87470ea61e8c180816b106a06842a9810b0c064b2c48b4835836e180c41a48bf91fe22a445f869d02660ae48a4873f0e960b823e3c6a9002e003c09182e522124d643e3888b120e21c48a487470f931f242c4487183be078c0f38871269a242a884c30925853a7675c8e9d04823ab23e3c7c7021622523e3c5890f8e1eac085887d2212223a9acc8bf021622029abc5530d694b0e02e805925854d56085914f0e8e1e8c9624ec19d82347411d8eaca1df4ad48a745a98d52017c02c85a907a53dfe02e80591aba3dfc11d8f9a8b530cac2d4885710aa21349a9869d0906135487784a88b531a2c6b885a90c6619b417d8fa9801e006415681fe8b53006c00b800f00320d8410286350d6a0b3433285510c9a194425085a89ae3017402c935526ae3ea411d8d70a6af017402c822f048e360a9aac05d00b2373c807822d1fad0a0e14186b4a6a7215c099884ca6a308cc1168fb8a69f4d3c17482ed10914d3e42682f310f94d3631d85c6a697017c02e93498b2e179a818c05f00b236941199030a68f216402f805b00b20bec426884902664d0c42a851f10a24d1c7998f41074634ea9a3c859109a0bec424934310aa147c34580b5016211fc9a2c635235d4d0e241860321de437a301c10b24ad086e18386aa83df07043b687730e2644ac3f281ef04360bac3015341a15a4cfe0098220a67b0a54912533b852a082235fc6bf04310776341868703b94ce607b80ed03414c962708138a31f03040d881830a6246ec8c79324a66f154c0d3533586220e4c1b7533383824cc614e8218a65f119c8d6d1ad0f254c7601c931ca25300fc894532d802a006c010909309854cae22f8386a6533e141198f80a64f0c6c1f8532581ca060c0b745418a8205ea991d11b04414c8602981b30dd94c7e1948688a63b0334038531b81d605ea98cc45b0c320ca41f953178fde1eda98ac7e90e7d16b639f87490d8a205c2d686a6906320c4082810b139520c64ca8107164d20a698a8829021620c298ac107020a222a879c2b902da43ca622c58f0b22311297dc08725f54c4e32886b8a623123c34451a387aa468c1ec530f807601ca986c331095e1e843d287d30e9216dc33b82c6a6170cc4984c58f0b614c1e338867325714c1624b8545249613ba981c675095510d61f58434a603165c2df52ff880a1e2c3ea52438b8216fc0259242a493163c924860ca5fb0af408982d8869f18f404d828c867f0cfc1a78022a5f706343d884aca5f3011405252f78b1e16cc97ad2410fad4bce88882c6a5e30d2c1ea52ef820e4b12976c68505a938160f285b89c034bb470283fd1c014bb61ff84011e594bae18b9130a5d30ccc973c80125cb1e8c25452e38f462002970c6330d694b7e2d992dd8fa61d1296dc2b5020a0b1296cc2b505894b5e74481811bbd4b560f292d38b1e16ca968c16d255d4b3e34282d8a59b0f7429952cb8a12442a964c51b21e94ace2a792b2a58f) (ReplayFast.packedGroup 6 0x3b5c03189431f5317cc666c0671275251e1c780b50162251c1ce8ccc9cf701a442c494780c601644a38e6d873e34a24a3c0591a4e251c3f08d249a2b1a9c362880e9987349c1cc8d24909b0164107884d00c6144c6618d251a4e251e1c780b5016211fc29585291a2a016402e8d1b00be348c69480670ba2251c4a94cc38a26018c426820f1cda016402f8cc3071e36f442e8e7b1b7d3d2e3a2872304a5218631f805f00ba17342f489530bfe218278ec3951b61375e42e91f29b73375c1ca8db89cdb21347364ee78b2e1702736c38f1cda217405a80b108fe0e3c0318ee70a561a3c43149478be617e44a34ee780b23b0c35a8cc7073e3312761c5551d553ac634184ea8b5316a46c44eab802e003c091811f1d3b1a4484e4e6d841e016473685131b9539b602c820f071e018c8b68db1072a373a406c0b100ba3e347fc81bd061a065c0be9039101a3962426c84d041e0e3c05a80b100be39b474e83b7075e3aac67890651c3e41ea755c06300be45b467590630a5621744314e9d871e144c02f907d10ba33cc03190811cf7218c2954e6d841e0e3c03180b501620e5c1d183a11cda41c4677906f08fe21748d7852a9cdb0e84031838f109a45b41d180b50162083c843847f0842217467a86b4909b083c1c780b501622134666c3970746333476f8ed11c3f11fc438c85d10e12136031805f00ba3ac476b823b1c3e019c4264e1f8be62192708c5552459333600d800f0d1e1a341af8ccc9b2f06ac6ec4cfb99f60edc1d0905699f741541d19060916f22dc1d7839720ad22de82483a320a1083e1c7806300be016445b8cfb1b4a0ecc10790551b2e45b47614d97916e016402f8cfb1b4a016c09f8f209adb35b47a581831c3d35b60c2817f1c2133ee67d83a9076622dc1c7806300be016c6b683091fc645b479481451f1535fe34692e09adb33ec1da88b700be016c6b6813f1e6d35b645b8cfb076a017c76b4d6182a2051473d4d3f80be016c776813f1d2534562478555246d33f61f5862099f7017c45b80590b0e0c246ad48f7892215d245bc39d07360e641c7806300b2374c295805907360e641ce8dd3072236dc25b838f115a331c35a48ad8036003c31a863306b922661c7852a90a30c5c1ef484d8d76254a424c8491a2e33dc0c08d149093212467e81831a8521260c2817f19f5209631a862b07e5208602f80591b4a0e6c6d547e180be0164694839b1a45000e005800324211f2602f805b00b235041cd8d388f8b017c02c8d630736356a368c0690bee0dac6e1436d8c6616fa141c58d0b61084e156830e841f0e741d490488417154494e4131825e04ac89840658da21dac1b74063a1ea0194231868b016a017c02e805b00b2005c00782130a3a147c1e986ab05f6048c098820b0f8a15d41078283049a018c789428380ba016c1418e6f1e0a05441868ee6850701740a2813f25860c34756420f80ba016400b800f0246016c00c8d891a3634c409e88291aa6154c18686b51af209046b285bd0409082e87a82130a3a147c03286ab05f604c4345820b041e08d4098822f002e003c091805905060c1c68e428386da02d402c800f003204f44148283104235a42ba81ff040a154c4714283816a01640078019061a35846a8857503fe154c141436d802e003c09180b500b6016400c8d131a7e34cc69788290aea0c340ff855322a1083e02d805900c63502105c017001e048c02d823b0466018c78e8e7d061a0544779413190b2213442b87c910a9018e00b800f0246017c02c813100c63b5c09f8dc28263017402c812d9d7204fc6c44063a6a6005c007812300b20064031934b040a04b46948d75027a08a46b1830d1b4104b609f822d1d55018e21e9353002e003c0918059009e39b444c8133026204b441288a9116e042c107820b06da34a406280632261084e87a806500b6016400b800f10a2238435587e1073a0e6c6a088ad10924d4c28d812304262152456c05b0fc20e7402c839b1a820e446db805d1b12006c0078019115a4d2c102835f1aea12ec1148d291b4204f41868d62915b01643f0839b00ba0e746c48463002e003c74e889908ca23dc108836b115a146c0918213115123de47b8d198c6a0c1c33647e180be017402c87e11afe370c68c822f046a35b47d48d969a33016402f805b1a72005c007884926a6146c09188550216348a3f0c05f00b60ed403487e11e6d214642888e185f61aaa428d0f5114e016c02c8d1900ba21444708f131a6209341238f051f523bd2471c63b0d692386442805b00b2003c00c88510422238c9a588e1040a079c780823b1a5d346602e8059002e003c09988d50a361aac468885105f62214091810b1a323ae468d824d028a3ab418692c69a3322144288059001e006410888e32696238410281e71a3208ec7555109821612ba7f1c05f00b60e7479a81451f29226643e821111313dfe114822d1b393c6697a92589e230ad40f3858d24b21a6c8964f0d9e1a246c28988d49e1b13f428088dc9d6f017c02d848f09d53a76459821112753a3e459893b04222162032c06521e939b648f88ad0422215a6cfcd2d029e355a6cdc1471a2535c609e8d34922f245c0ae814502a239ca48bc9171d1e052c7364917827e055c775483fa13a20fa473cd3b027a3492461c62d07e522fe0ab813f1e45218e25c86b490bb))) (q (q (ReplayFast.packedGroup 6 0x387a410c8211b4d23de05a80b122cd22de1c788f71f52103c45b8ceb19e604fc02f805b1e660ed479b48f799d622dc02f838f11ee2034679c0b5016221740de909d08fd203640683a9075e41f247bc38f00be3ea447b4ceb881e33ac07e8d3f116d33ae2078151116d247e214842b0d69083e107883a91ef33ac1d78cf2916f016402f805b1a72103c6d28309027a356a107c57d041d218e0c280bd011521862ab922c909b00d48c746c78b7e162634184c4881f0e3c05a80b100be0164426840f0d8e1624730847f10ba23dc43088631a45218647b838f10ba02d4058847f00be017402d805908923b4c6908d7d1a6e36dc45b81b309a617446ac8ed51b2a198475585e91b72247c28d88609dab174411a8295018e48941bb800900164cea769c38f11ee02d4058847f10ba01641ca88631a513b4629585290aaa123c2624ccd80be01646664e618d8e16247304ec380be01646ac8d5d0722356a730c05f00b239ec7308dac9cf733ec6db83911b9d39866de83a71b8533366668da49baf017c02e85e69b8b016c02c8d37072234ea67dc39b1e3923de02c8017001e1a443478123196d1f8669b83951a81162667d838f11ee1f841d78589081e017c76b80b5016211fc6e2886390c63aaa67dc7e1075e0ea42c4805f20f923de3f083af075216241c7805f10ba41f2438c27101191f862c486c700be1f84406cdd720c51f8602f86c70b123b2402d8f2919d60e3c42e8145116e3e2a39bc633260116263f083a3073a0e5c363838f00b621c47688589028a3cc22c4cdc511ee20347c68fcb0e6e0b4c2c448f79b8a21747c888b78e6e1ad2438c05f116d1f861d1839d072e1b1c1c780b5016211fc83746c7881e0e3c05a80b10036003c47b86c706b612ec3f0839d074611fc76f47e180b20e3c00d800f06b612ec05a80b10fc211fc69246c7881e0e3c73d86c711ee0e3c67d83a31f5221c476f4cfb80b23ea44388d248d8f23dc02c839d073634a2235c6c708d523de02f805919f623dc7f18ed291ef103c1c788f69b9b017c02d868309dd23de25d88f699f70e3c05a80b108fe10844568cc39f521ad2403c7a50e920b2a207c807081e21342ae927f071e02d4058847f0842330c786805f00b2349c76a83971d9d330e20786b3071e201c05a80b11d8611fa403c40f109a017c661873720ca373239bc0b1033206f2207c84d081e1cdc832805f00b2157493f805b1b7a36fc69c857723e51cde898805f2091103e4268737100e3b742ae927f19f6017402d840f074641148088f211e85103e2ae927f19f60e3c05a80b108fe0fec02f805d00b6013c00b800f1daa40fc79a90031ff2030c0d98233052a103c21190751cc201fc2229291004e449436d808b04e205f485d8fd09dbb201c02f8737109a157493f805d00b63b7482a8f251fe240cc790c4d30466215a76ec05f109a157493f805d00b60e847908feb2062133442b48078e6e21342ae927f071e3c341c780b5016211fc02f805d00b601640278d9d1b7e34f46c284490366374c1ca85d1046a36cc20784231b8e343c40380bf267939b61cf83ab1b5933ee1c78f0c8e6f017c02c873719f6348c7368d2699f71cdc67d83a307423b8267dc05f00b639d40a68ed49987017c6618cfb1daa0ecc7694cfb87420e7476e4cc380be01646618d228e6f01647cc873719f633043314cfb80be33ea39bc05f0e6e414c1d0839d20b9414e82a83b320a53e667cc884ca0cb017c02c913120fd3fe67fc9065076e419a7fcc3ad1ff13e666e28f98a4230e5c1d183a120e13e6635a830d071e21742ae927f24223e64786855d24fe016c02c8d5f1b9634f42be84d312353e6602d839d07423e640a28f3ea4230e3c42e805f1b9b41242ae927f00be016c02c8d5b1b7e373469c91f3899a246a8d7c1c50411454696e85b8a2630e841d1839d210d1c7614c871ca0ff432c6e9805f00b2432c1cc8dce8e6f017c02c8da51b520e646d347138e261cda38bcdc3072636da1b4c295038209c438b808d06d21b7c38d8218a0af41ec6df4fa98036003c347868d06bd39ee25d8eab0976251a6e2c017001e1a4434781229a1b37142008d0c9baf0ed483349478036003c1af863906b523de00d800f20ad22663468639213921364268947113223dc73d806312860e3c02c91af0a5612e47d48db70722375c6e74ccd9b560e546d148f79132213447b8ccd06d644c283dcdb3072a374a47bc84d00c6250c483850b11ee226402e80591b0a374c03385d1127523de42680631286241c2858899128e0e3c00d800f11ee415e1af835b0c723aaa47bc3a3072e41c244cc84d00c6250c02f805920ae23dc483850b113236fc8328ff9875e420244cc063113123de7fc894711ee12e43479057109a017c02c8dad20f624dc19791c911e541ee25c868f25c123de02f805911ee45446df48f7a0ae0e3c05a80b100be454483f9065075241ec23f8555097e123c47b51af871e45b282bc84d00c6250c1c79057120e142c29580631286017c7d49080a0af21344a380631286415c02f84bb06a224dc2fc908122a3213403191511285415e1c7801b001e0d6c25d905722a313fc898ceb71235415e1c780b5016211fc00d800f06b612ec02f80591b7e412682483b3076a4202824d07b076e41f27fcc84d1cf53f8e69183b51dad251e4a3884d00be) (ReplayFast.packedGroup 6 0x244447488f5108e12fc24784911241211e28f86bb12b11cb603d807d10811bae00a804124720fda32fc0b304c200841f940a98fe221bc359807b00fe01e403e855d015221e4319894b03d209dc39687290e621d0c87b878b0a6e102c498832b06660cbc48888e9092212fc262851f01fa384c4ac40a98fe218dc31980a90cbe080403f807d00f2390c319886f0c6e0fec7d786eb050a40b401c8d8d048e3662375c07d00fe3ebc03c8e430c6621bc31b83fb202e1bac0668d8d047e3662375c07900fa01fc721807b1ec6028c0508191032a00e47c18ebd02a2363232fc0a90fe218cc31b807f00f2217432f82610026073436a80d11cca3484716822f1b311b56319807f00f21b54690889d1c591b56319886f07f601ec03f80cd014a211c0ca86d48cbf1fc431b885d015218cc42f865f0402383232fc07900fe2174690865f1cca399c13085cf0032076c18186eb016d383603c807f1c5a3484319889d9c9208a46cc485f90de0fec050801304c1211e7ab8f531a8e366236ac07f00f201f40c886d51a8e217c423889d1b33217c0f488469a8f351c6b782331f75351e114822d1b311b567598f7d02a23602054c7f10c6621bc31b83fb014e0004054807b00f201f422c83f307ea008400a831b0642150c10382611c1a3d447af8f610142491414280cd1eca3d746a38391047e1b5276ec5d30bd60c0a76ac45d09ba486a43cc63710f1248603f8921212224c24a0c07900fa231c43488fb83d209da47ac86f0d6601fc03c807d128218c43168875127207a413b872d0e521cc43a190f70f16102c195832f0666242447d84bf098a23d407e89451c270bdc16548fb80f601fc24084910a7224aa47ac93911be0ccc28f890890df18cc437863511e921be31a886e904f48c40f488270fe521be31b807900fa21bc31581e911f6227613b8e132461219e08592c49097146425f47f18c562274319889724621fc43c5807f00f218d4444840b0c6e219c03e87f30e66212c2d78276909718dc4338633112e18ac44e92310fda1f2c2c785b303ca212a769c5f125453b0e2f881e51cf7094c92c8e618f9e1c82711c01d0022081270fc5990c5a17026ebc0d301451afe00186be9b8b125c2b784e69b7315bc9284da5808e04926cac333250933366668e231e9d33e60ad8d1299e70e744064cc39986432a3faccc31b9e1fd46e94cd396222fe408689b6998744c48244cb986660cc451f499598de0ccc625454181f215024c2c0cd2411251e01d90aa921b073410148f78922151a45fc5a3004522de18c91b8915b0c4c1fe83de90bb074c13047e1806e0e9c2d783368f931f243f0897503ce26123f0c1e303ca26523e4c95b12da07a44ae47659a4e052c73c4715874a100c01980c1087a0c4438a93350eda1dbc3b28793066a14242334715874a100c01980c109f213f419a892f08cd103e27c84fd0a06319a10ac215120e13ec47f42158a0e13dc48d420f8ba64cc2097c05b116e04bc107821507420e8c7a1421580b6016469e839f1a81083e02d8059025e22dc1c7820f042a32e46968cf30e2908561c783970f920e8c02d821519e63bca107c05b025e22dc1c7820f072e0e741d187c9081e1f847a0885d0d691f8602d87e108423cc23f0c05b1e81103e1c783a3073a016c05a80b108fe3d02107c1b5025e22dc20780fd071e02d4058805b00b2006c00788bf19f206143f0847f115a34ec1ad820f096e069a3f0c40f025e016c02c88bf19f206140da88b701fa0e3c461820f1a76217447b84210fc123de02c805b19721ad2461c559034d22fe02c812f00b622dc38a805900b60e3c47b87e08f93016c7d48cd28e2b1f2469d41ed8dbe1c540f6421580b60e7410a48ad80b637141cb839d1e5920fe34788218d1614aa097c40f027e04ba1b4c555098904be09788bf081e22dc09e83688f8b19fc277436986d20e3c3e2852886d30e3c02c868b1cf6118c6798369072a35623e2c0fd071e02d405887c50a56123c26285570aaa06f423f8ec28f8b0e3c05a80b100b21a2c28d80631cf61574231885d08fe37346eb87c4842f1214254412f825e0e3c45f88b7081e085c456838f1f5204fc41084b70d6920867d4801b001e0d7c1ad894726961f1602e805906d21f142e88d8319e6354a3e2c90d020e20fa1b4c0591b9e33cc6b14217827a103a097c40f027a22dc1cd839d071e22fc09787c51f5202c402c801b001e06f410b835b06ba12dc35a863b0142344210bcfa900b2156435a842b1a2104be45b88bf081e20840178d95042e12dc1c78fa90036003c00c8369061a1ad4461835d07f618f48c980c107360e7402e8059009e36246d0812f1ae9230e060839b073a017402c804f0b7a36246e48da11aea0ffc0974369873a1f1210bc38f042e22fc45b8d95096e330a10bc0b50036003c20c88c306b904be0e08295045221c41b486df025e085a6cac38f1f520e744a3801b01023654007835b082e1ad26cac38f0036003c1ad8463016236542ac81bd0f89365600d800f06b6251c2194d3f8a8605d269bc1ff0b89348603c807f1c7933ae1cb906e999b06140bf8e16917f103c09f840f0286016445b907b116e0e3c8328059198a33aa410c40f00b222dc1c7805b104234d46688397073a3c7c67588be9043103c09f8ccd00b2103c09f8cc1071e2084675c0b50162)) (q (ReplayFast.packedGroup 6 0x4f260208122a78f16fc02581fea78b120c97353c38a2613f45f953c18a1a13e460153bf8a262ffa9dec63f2777157435c53b9a6a642429dbc45907e94ed624c8688a767113c1fa53b1822a07f416c5237856a078c91b53af8aba018a9d6d38b275701140d253a98912157c86f53a78aba4e84306507b821641ea2f3c1cb0bcd4e9622c83f2a7472cdc35d8b3ca74318fc35c539f8f6a1e7c08592caa73b195423a86648d7b1af43b18336a737165c2e1539986fe178a9cbc6331dcd4e5631985c6a72712141ee8505065a1194254840527231e243d0538f8aba4c4a006c6ff00194e362428534a71706840d280cf01412dde34b869316ed4e26284850d18394e1e5ca850516d14e1615a869705bd24264848b17168a14145964909a70a24242888b08a70b2c3c2858b24a1172dd42858b62910b04bc4424921a10e3e742be908a89eb13d44908515081e315227ad387270a13d29c3cc4f18ce13fc5fb538589ee142c60144f5983a13d4641538389f62c2a9c0c3f526ff116422d86b8a6fb155c6bf537b8a5212fa9bcc51309fa2c2a9bbc5150a062cc29bac4fd15ad4dce27e8c7aa6e3140c28b8c02a6df02cc2ba536da19a46ea9b5c6950d2e2dfa9b4c35106360fca9b3c1e305854d96247851b097d4d8e2f385e526c3117c1c24ea78c723a9a9afd0c103fd4d7688887a8a6b71ed43d590dea6a71eac3da53518e5620429a5c6bb16854d1e0db8186a68b18fc33353438c6e1ad29a0c44f1d7b3af41f9504983d2412208ec01f002a047299ec04101a2027299dc06902d106560ca84c4a6630bac17a8a2aa65f1a3c9a24a0383d2280a988c7430f960b2498885b6a1d70ad408282e921d6062a994c54f092212fc91e831b263f01241ae5311865603f42625303a5be0b2a97ac45b0cd54bce2a784910096011c2624d378c6634da972cc61159a3b4c52e52e18c661992308c63307ea0fdc227845b0c2234da963c48915914b1698492e50fa94ade31b8664a22f156488b52a3844217aa947c10b095548de17382c2a427141419884a8a423012c1af5209866648ea901c087031947ce06b9340a37704dc27751938a1a4c328c7d2b7095d1dce3f287729f533ea43ea45a38b4608828c0c4f121e9459e15a91318d361b1287cc1e50be208447d650cb825e234285dc2b5058542ae2858507136941fe29190f4a0f74adc43346f982661e9437c8164a0eb11dc33250678c7e1992832c1e314f5418e17286aaa0bb010c0525053856a0bac161504f864e4c7a824c1e7140940fe2838c7c9a6f008400a8d36a063021c13b4d3786520c6c69b502b8086027a7f1cfe3051940a616f881b25b1405e96e82c89fa31f543eb87490f463f441644ff985160a34021809f1fc7034c3364fd18cf212b27dac0d3013d3ea63d184ae9f331aec5924e13889e384a7c6c1e724b13e0e3d193029efb11942024f738666435a7b7c32108ae0fca7b2c3cf007e0f5a7b0c485090631d27afc4f719013ace75982669ebb453c16282b516ad3d4e2ff85f315053d4628a8517182d3d3e3f687cb26113cd687d83049e4316446cc4f1f803e0054091447988f202da78ec49900453c3688691bc9dbf12b476ec7a30fa93af6194831b0b7d3ace0ed81cd0b813a9e1a493009ccf2044732d1110f3a0b1433c84aa9987126c34447f599861fd2724c485245243e42544e3583ce2a22715d04f1b5138a63a187b49c27116c3344841908244348a44e0d86d617526ccc7dd0fda184a6c6c1fb0b8935be23b834907a535862f98ca29a430aac1484cfb8eba0c12679c5050a0e308a4a8c5050a0e30a24a5c331250925068998290900f201c257493183a6099a490c5050a0e13cc60549098a0a141c58b48f582be3582474c0c5265d231e030928e915b110c909489d81aa01d23e3c7c7265121e606582a8826b06cc09a48778896480a152c2350549202e220880a90eb118c6794871806221c2437c23726a1218e1d18cfa90bf48447fc44358aa210d242ec68f2621211e06091ba904f18d48c04809819220223fcc43b11591e3601788628f0702ec3fc47318c5a254232fc51b1d6d0676020819c800318ac000865f00f201fc31b86330fe21cc41008e2c8e6318cc31b88468dd70fd41f984910636131236ac72d118d197e32f800100f201f43f886370c6608044238e288cbf1fc431b800110ba18cc43783fb00f2098401081cd03b60fcc22d8457108e38ac71a8edd1c4d02a62c88612814f174c35f40018fe202a432f86eb01a6033c06680d10e6218dc43783fb00fe01e403e86330002023c053902b20523e0c2be8875104e24e2053c73110ba09840e686d48003029c000807f00fa4be40528013008609848158faf204636348148f830f1a0ea48d688088dd718dc437863307f6028402080430072028c423807b00fe3d4c6b78ea7032205447b9465f8fe202a443783fb0d661bac05980d307ea0fcc010801506360c9c2a386370cbe02940ca84c50fe221bc1fd80a50c66081c3c146eb90de0fec35986372536028c0508013002a010c37583f3089e09843c1c86f00f601f43198783108e3d447da8fb103223dbc2be893906662422423cd990f1b079c0f188768f0701fc03c840b0f061e343a987330e5a2502398c86f0d6601fc03c807d10f218cc4a581e904ee1ca439890f70f16102c1958333065e) (q (ReplayFast.packedGroup 6 0x643f580a10c6e0ab4a7288270c7e1934479893f0b22183c306825507ba0a2c1468929241e43142a9809e81431f3c09788dd00ce518449d80b50162017c02e80590036003c4398ed3126e1a343198d6f11e602847478e3f010e20ec35a855312520fc480383dd127e193439854e58c6e0ab433354e382663c4aa70c2ed1165537e17788b2a7774eec03142158992085448984f3128521e614b88789f5f18ac7d749558c722552438c0bf10e110d6317843482e3154c0b841f38c7607ca927c54f249d10c607481388263014c09841ef848a07ba217c4310d6610baa6ec03d221d536e02490d5023d16862d08384a9b31f3c2dc54d78c66506aa6ac10d229d534e024835aa9a30af416b54cf81ba4512a66c655016d1ec6242810709561ec488a54cb88aa1ae2a64c7651d8e36a409f8f249a43024c69054c7808a01240cf54c58c46426c2f5505790be415aa61c0cd014153062cd83450b7d525ea4b85c6a70f054409e8d32a117422c9c353bf86ae4efa498c9310bca192c13354bf834e068c0759274a97b012409154bb8b3a5292a5ccfdb1ba608b480854b7964a085c59b54b584ce0a3aa43c1fd290d52ce28a8c2aa96328541ee8a1084e709641395375a6ea2b9a6b8c04703fd355e48b8d571ae2347aa57c2592902517698a860ea5eb18cc8ec50198e92205c3534fbb868a124c2624faf8c96188a725ce2d1f7609b47d74e4588e64bd2718ce312032392c1378fbe9c6338c413582711c8938c6718826d1f65490e1f9859b248505c60b8945c9a6f34dc1fc54ad9a6e0fca88ec633223952ae12c82fea23b1cdc88e8ee6a95300fc03954a7983217d4523511d809644741ad54a58c661702423c033108d4f1e34281cf278d528e17682f315f51d963b28157028234f290fc01d243d510e63d9443191d528618d8022a9070c6c70983f08a17520c5d5850b1779520e2839482a9370fdc2cd831b0b8939e6a4d8e991a4e051473c549f94ba0844631549d855a0a42a4dd4991a7a05447785499827a04fc6af549786b6166c2e05489855a099c145547da8fa2a5a193c32707e1422e8458511291140ce6d4903304663fc2297c755100614bc180549588ba0e1aa49cf9d1ba605147a1549184b209daa47d1ed265619aa861c553093e05c4861948da74a152a861c5530a8a151c1f981712185522e70983f4a9132d745b1850716d1521e84f9475021e0b5a6c9c31928e921be6c98d6b10de3e929b8c51526e152160f18250a90714445d2548183c64522a3fc0f50d1140868198fc304d64082a3ecb0504b22d3a976d2ed0b8151ee12f8626a8f31704342859b0b3a0b64a3bc10f004551d615d82bd00454efe1a293bea8e72ae4573850515a551a624b8544a8a351449c44d93a8d2364aa38c45308fd51b6a36866ca8df143c28a8bf6a8db11fc22a8666a77f0464a355389a7124efc633546ba5fa0b6415d8022a8d308fc1148d7aa8cf36ac81a82331fe94e1e9c38b7aa78714249e14d939fc221bc6c94bc389062f0a943d287049e092c11c8d78a8cb03b40778688a8b7516c7f0823b1b2515162a98544a8c70adc15a8b54a8c321642fa893aa8bf024c0d1545d893e151aa2dc235049a35eaa2cc0930519515e3469356a8ab024c155828ca8a7003c00d805900be0d841ea54518a1e145c5564ac98a1e140c564544f88261ad2a26c13709d5512e57681e9169951260f481e71415511e18c8388a88b163c306544387ba30ca476c12f11d9510640886a6a87f120c533543d866650f2986c10b26194ff69fe8216a87b0cc45f8543b83d250228d4c48923514b1e24292c6a873140c63e5331a62e426257bd33105e22bdaa1bc67926cd5026a0482c2a86b1aec5a7501783d2405c942536da76e4db2a19d0e7061d50c630693170a6d50be34488bf8b4222fa2d6c6970b5950b61788a2886830d04262542b891e48b426285192853012c1ae80210405509e33c8534a84b1f2c3a182cb058603f433b93f30989508e28c922ca84311742ba541f86663ea46ca538fa71e14caa0ed15708cd506e32893130cce4614332538da1ee4e327a7cf4f27dd16b615a82eb0d8a4b9c2d6880f058616bc35354198bda17ec53e541788fa19aa9fcc7cf0f3a4b4c9fc84aaa82b4ad425654138d3a0ad440054118906163c973540f856a0ba483d540d9dba3652a05d3910819502696e9284a80f0ccc1988beca7fb3b74942535d89124ff2367c6cf0f991356162935d09a9501605787bf0acd464e0859192a8070ad4174810b05894c4624093109407079c5015401856a1a743ee53ff82d60682702c5fd00d21de470253fda1e242429fdc55927e14fe607e81df05b14fde2ab9364a7eb077c16a4f1b827e3c6a9f9c32b0b6d4fc631a8372a7df163c30753ed84ee4b4c9f5c7330fad4fa60f492f6a7cf0bb457853e581aa069a9f1d1110de94d4e10885d688f304cc34e84890abe45649a984d488e311c423c53e1a62e18329efc02109414f762568edd26114f6e15a82e925754f662f79258a4770f74202477783d242ea1dcd23b0eee0ee23bcc7d50ef20ee29e9c1e527a52bae2c68aeaa6b712242af935b22b14f5e336918707a54f568f7838ca7a70ccc10b8edd0b714f4619992c4a79f0cac1b65069865a41b483483ff1cb54ae615a848525714f3615a810b065a463a9e5c1a10346) (ReplayFast.packedGroup 6 0x13c442a890b0be217ec2fe8a612a3e19f41bf85e30cfe139c23084eb0d5e54748eb551f8d161a44a8dc10b16992986345869102162c5a485c4f110aa1a3434586911216042c5a4490b89e2143c42ac68d0cfa1a2c34786af0cfe21545308c6b121617d42ff8c6917f2546ca8f4a618cfa1a2c34786af0cfe17c42fd85fd18de244ca908bfe90ab1a3433e868b0d1e1abc33f885514be29942fc85ed14822984a90c37f2a3f178c2738461016e547623e866d01ae0f5aa8dc68d0d1e2fe41bf8c68aa331a343478c510bf629621c9c035072550c61ee9430aa2f13bc27485192655545612c8304a6a71a6c9a955138c561934a898664a5c318cc9709513a9f2199a75ed37f1d79544615a869b04220b9c9b385d70fb21cfaa87c093052147c634791f0aa1b079c17382b525ed542e890822103aa0b52a84c6570bc546ce00991b2aa0f0104052550585760b52a81c55506a212faa80c46125193f9e230845924151c4e24b83268b53084415c82de85470a8c2d48d7485470a8c119822d1f810a8e7d6823f1fcd07ae0d781a91a59070e0618293038600ac135823f05461c4c0f554ff8afa06e2a7ec68f29f7153c35a54f9a30a1ae2a61c6b3051900e601c94c2a48b010c92246cf890a163c19985b107ba1b3a966c48925993ebe2cf8faea10b18e42e34415882a0104922507981d603bc2a350778aae1312425c48f109540d6325920aa0131ac40d044f9991a13e463740a78896029a800c0bb00d53ee6228838a847b08f47dc9001206a08a47fa4fb99f7209041178fe09f733ee411a8fa4847b08f4125824504723e8a11ed001045608f47f35007a50e21ba800cfc11f5a08c47e24f49865e16c270ece1d200e41dc2e990849c3b387480085cd201138762e885cf20f1383e707818302fe3872707ce0f030a3d22741ce831bd53a6600a80709d0f37c474381811d3153de74081811d213a0e74981811d0553d65428a1d03d2282a792c1e303ca2d226d4c03d26bd07b6018827103da21c20b0c2331c7d0576169830e828f05740b08149028e36a20b0c15d1a6a058469e415d82be05740a28f24a9e7009c04454f181ce05baa77c459264d3b8e0a28e7c9daf3b8c2698ed6a9db076412f48b785f61ab21ddc3bb116d4e1e0348d289b370044a764d1d85720c020a9c1531b3515962b293871a39366e0da89171b36355aa76c01f06b953ae010801f057e4322a74c13d028e379aa73c07d052609ac89251f981b247e2a70c03d040a07fc31d85bea9bf267c4b5821113c94d660e98220a69f00ec091533588ae0c841c652c38b9e4ccc38f87e70c0107be2e881ef06e149fe9128371239f00240058208a3070e648e7511d86364e9220fc62d083d446e029805505c543ee2f685d89ce318dc145436782160d9a562c10d25b12b0e2a78db8951b19442f1486d951a2b1c43689fd0bea17ec56194d715892aee21d8468951b2a3455e89fd21f61aa488d4a8da1f62aec35582e51ce22a349aa8aa2a23739c455585f70bfa2b1488e8ac2a1f7446455590fb158a446c3198ac30bfa27f288dc86d283543ee55585f713f939c643689fd1ce243ec56385fb29ae2b0a87dc6ab05f63a3e56386bb158139c64fe8ac50bea238456343298d06151c2a583292749384e2a9837292071ae42b788ff88b20fc247bc68709d1234608c923c917b2b4c2848ae6915314542878acc911f167c2f2464f9c26193c310488b88f602da41dc58f0fa61fbc41d85b29103012ca50487d8ade51a229ad0fb0a69215e379845109cd20a606584688dd301443744823a236088a3f0c3fd0fc1180e21e84cf2669176e06c8059230515fe221831706dd076e131825f03b618821c9c3110726129c19a456582a20514738441f8b32188a084c5db24fe0b8a080c64d0ccd013e3268622801f153c47b400da69e0284006800f0d762492007c00d111e04bc46a80a100c643d4007851f11fe042c35583090afe4b0c42b400d801a43d4454400d90fa1a74050804f09e222a403185650abe04cc20f8823110a147c445848311023a3c15c874d10061d543ce925721ae04240838101062a0c0417f816f038e003220fc13300c61574050855f0d3a04bc15a82e10e9a44443aa879d0c06107c46888d70a9e12442a3816b229a22f220fc00f0a3e240c96c80630aba1ae441493590aa602d400d914d02d606942a48373083e185c1f954619e4e453a7cad2d91e4f4ad492b4e8f91020ae417048a990fa24a4099805d00b6016417e88651a6a3c1c11d8f269147079ca04487d825e537c747887d114e228ca30851f26aa22a2747c0a109fa3a3c050857f0612017c02d8ef109a63e52a6fc06328c324a445c527f89a21b12862c767066d003e00b800f0a3e048a747c05f00b641542698f249a2718741f9494382da456249fc21110c924ee4a6893786960db2494c6bb0141246e02f805b120f125c2b784ee91e704fc46ec13d1ac522ce15b86c490b349542ec46c18d8201aa050c0a110b1225628e927e814302844a194e1025e237488c80a11286538409788dd0d52246c459813300ba016c02c8017001e241c35582fb112a048c0858e7d1cde08ec68940a1a9be0282439c7cf0fd6496441dd3ef03be095414540a180ce24ec349946100ba016c02c80a110221a9c7478d89029a3c4a050c12f11ba019c49d80b1001e))))) (q (q (q (ReplayFast.packedGroup 6 0x74c6f184c90042006414d8df7214642dc6f984d31bd61784857c45f0719428e149954b1bc91dce22c8df2873f036c8eb433988760c4c1f0403787863a648514025a15e37846fa80d5006e37dc0128de5230e01d48568ddf071e00fc1178338804b00946f58df5046a035403a9189071e0efc6ef8339aa564b0a01bcde10616379401287731bd500966fa8235006e37c4a9c8def079237a4188839f0ba20a5406a90ad231200946ef952b03820ce201bcdf501aa47e403a91891bde0f146ef80371bd542be99f90ae806f00dca9c9266aaa747bc1c3477388be1dcaaa8c01526c1553e2699530a8ff04e4079947eaa9b051467b554b81ae552667b80db028a3772aa3c1b3036237649038ddaaa8b13946f950a7887e429aaa1c3071bcd550606a953f9bba0f140a48df0aa7b1824133553b8b9e37d2936d3bb1bc947ce02c80d7016d24be864926c8fc345946f8471d872237a401f871c848b17446fa41d59992004c01081d703aa09140e981df01aa036406b8de50512074c6f1826b1be237bc6ee85831bea09045024245878a3bac1c280b300e100de1888399048a00dc6f280cb0ee6116c6f68abb125e1f823b9c0d503df016405b406f818a01aa01bd5391be201bc6f48311073210f48c38ddf2a5600dc1868de703de47cc6f04245aa7237c40378de9062237dc3bd8de5230e377c3b98245061a379aa9cc0d506ca118c2789539079e01d2a9cc03f215d519e065846c87330e741cc839119ee499e6f8806f1bd11dce2e68de92a560e5493387730c0146be03e91ae8ebf08d46fa471d871e01ca2a0c0cb053a08cc1ce80a6800f031c0d680068a7b14f46f1871d0e3e1d7c32186090c1637b42a190cc8a7b117402c8cc9016e03542a08ddd0356376489392050a7a519ca7642a5837e07141338de2800f173c11a82952a6601f40038de3054a0864134871f04c61d7ca9bc6090c8554ce14a8055041244940df81c504d2097c6f151c3815a37bc3bd8deb00be115c8e19533016d470e1908457214a0fe41fd860908d2470ca9ac7c10f2d54ce6f7877b1bd654cc6ed81af036237646f984e5027554ce2a18df3036606b46ec8ddd01e206ec0b955318d6e37ca43ccdf50ef71dec43c8235048237848908dde8ef7173414b843d0e6a1dec323552f8276137c6f8839f1be954b69038ddb0352545e1848ddca8df37d411791871bbd519e04981a6a8b702dca6691e908a619a29c4d38927bb145ca3750fb808e047a7c4c48f2a2d3be6287851518c13bc6126823f1fb53bae26d86889b3f367c6af8f8902963bc26cfcd9f029a058c7754dff8b1a43ea45ec8bd04de09ac6ff48bd9bf209b477c48a9915222f2943d28712fe042c4ba5287820a041c5474ecda5063b32939d2731db210046f7527388060ff46f651ad995a14246384fa3818a46b455d4ec188be49cc2f0802107193ab64ca8cae9c7310f42c1839908d935e600a83869ad70ccc6b2c48327b9355e35d8a7a9a5b012c1b0412580820492688c7910efa0f82682c04902492aee1fe8aba94db32342fd8a6c911f192c447424f849e3f147fa822d1b55093e127823b045e35aa127cfa5048e35ea121c2431f5a093c6b24243848609146c44997939a042c4cb416182c2344468282351a01344611d824d1c71058672681611a2120d6943945b28cd1f1e3e388351ac5345e8fc82a2884b034c21294708f5f3b043d78d2904663ae23d7cead046a346a151c2a31a2e3e8c3d74d1785460904123822f1af1245e0b690fc82a7245c6ab81531a2e050469653e1873a0e446db53bb81ae01d2975c64d2776544a546c68315194b5e24184f709553a1e2428107095533366668e86a3330f749f08532a0eb18d483a4ead847609347564ea184de09b475047e78c7a4272303c0270c0e40043f386d89e8f021c206480d8746203273fd2d71cfd3a2670c8f4703063a227d1c23b049a091c7d14e8388864baa6b6d4811ad346641394d039ada3a0a67fcd031ad233fc1358d049ad309b41378d68aa57377c2d78de88f5f1ebc6b24d8b89760d7a6b3c76f06e1340e6818d6704e2362aa84c59f2a1154a624b854c9e973d2c16355218042007c15f53f3890219d49f99076aa3b18e42df53eb8c6e0dca2c4c55506a216244aa4d8d8c760d5c6c65065851e034404f48e38d1a238a824c56f0d71338e13c93eb0b6d0f9e1f3862099b71aec57a4cc78a8615d265dca17167e0794549499ba092419457048558cee0b0a3a0c7410e991f8e36687e282b721540aa8cdb10aa056c28785151336338c346868f0d22318452e81e71649266e42a8159198d056e0ac815502b603f44cd95212a3a1ac465d81a6aa3b1a3c3458691165a1a346358a6503ce338c17e8cc099c74624671499b9336547265dd12f1975549e89685b093371a2c348850f0216041c4cd552597ee04344da5523812e0a42a39c76b0ec5108e2119218921715cc8f44857921619fc42b80b699e71a44345868f12121a34a3981e918d633cc65355218d161a44284810b1689547e28a8c62aa3b1a2c3478691165a04144e8551993a2042c4cd490b8cfe016c02f84ea90ab2154a8c951d12155466345868f2a323152a8ec68d0d161a44a8e810b166954762fd903e92171a2c3478a590a1e29ba42ac4f110aa143c48584f110aa1a2c348810b1439298623e866c9217) (ReplayFast.packedGroup 6 0x11642a183f90c3e17aa1bbc459198d0c4e00b80b9216e02dc2298dee835f00740d782211bc106be0d78de5062606bc6f280a71bb20c1ca7441af814e37640d980f51bd6014c14c8011018e0ddc67b80251bba06bc6fb83990dde05243ba8df1234e01ca1ccc01d00fa01fc6f1820f1bd906be06380a71bb206cc07a8deb09a60a642e9875f035d0dde06380a71bb206cc07a8deb09a60a641198245035d083e30e8266835f48948e78376826b083c09a8df7014e376400b956d2a9204d46fb80a71bb206bc03d80f51bd6014c14c843908b6118422a86ef1bda37cc6f7877507c5083e09a8df7014e37640d7807b01ea37ac02982991bca031c1cc86ef0eea083c22d846108aa37b46f98def07c70c5c269829d06dd083e6f280c7014e37640d7829900f6014c1cc86ef0f8655946f0820f05ba379c09a8df70d6e37cc07a8deb014e376426981351bee06bc00f8cc90ada15ac29685311bda0fe41f886170612377435a857d082237ba1ccc1351bee03d46f584492a61083e07a8deb014e376400b83991bca031c09a8df7014e37640d7807b01ea37ac14c80e32a9e1bc209ac0f51bd655946f085d3014e376410780c7026a557c6f2420f81ea37ac22595651bc2174c0538dd9035e01ec02982990dda1bbc895877507c6111c6f2875f041e002c0998376888f029c6ec95651bc2557c1f1c0f51bd6112c0538dd9035e0a6403d80530dde1dd4376912b2aca37842e9821d043e1d7c00581c11bca0dc46ef838f00d242a467b413581ea37ac0538dd901c6005c05c90b7016e37bc229844f1be604d46f643998872112c21e8df71bde533caa680b686270c2c6ee40f5814e3764008831319ee03d40394313814e0a966ec814b028a545a07ac0252a7d029e0788ddb003e005cab28de1062602dc05c83e31bee0a946f680a71bd60e646ee80dd073e379407a81b11be613941c2838f238637d207ac017062602dc1cc8ddd1e720f8c6fb839f1bca110430580b92aca37840788ddb00f603d4a994399854a37b41f18df72aca0e64ab4888f08e10e660788ddb035203d41f18df70c16005c18980b7017255946f0805500f60a6400e839881eb0f8c6fb95652a763782053c2a51bda0f8c6fb860b002e0c4c05b80b92aca378402a80f11bb601ec07a8299003e174c22580a71bba06a437686430f8254dcab842a587c637dc3058017062602dc05c95651bc201540788ddb00f60a6400e8447054a37ac2e980a71bba06a41ccc6ed235e1f046f1953d0c91029e05c80251e720e640538cf6854b0f8c6fb84470c160c4cab28de101ea03cc14c801f19921afc1c685c90d12167c32387f70e360a9410c46bf87c637dc2238017062602dc05c95651bc201540788ddb00f603cc14c84c921a637cc0d885312ac602ba321d52f24fd0f8e3058017062602dc05c95651bc201540788ddb01ea03cc14c801f19921adc3448df303620f8c6f692910e6a439c1548de48c170c4cab28de107cb55cc6fa43e38c3255c2189d5651bc20c4c3af8de528de33dc11b9542862755946f0864307ca378c0788ddb01ea0f8c6f5845d08ae117c6f9854d1bda37dc0d885310c160c4c53b43e38d7e37bcab28de10c860f946f1843900aa03c46ed807b05320f8c6fb846108b637cc6f681b10a6202bc3df917687c7071421c80f11bb60a64008820f0ba61c7c8d7877503620f8c6f9831708b237b235fc64307ca378c21c80b32aca37840788ddb053211448e384531bd637dc6f985d3036246ba321c0b32aca378407880f5216e55b46f78453089e15343218ddb216e37bc2278ded08a637cc29884511bee17a46f090b71bde11446f585d314e9190e96191dd19ed0f9621c95651bc203c46ed829907ca06c40d48df31bba118422e8453004a37dc6f58def19ee174c1cc86bf046e54b46f343e5887255946f0805501e2376c03d82990dda1bbc3e087812ace37dc1f284571bd6190c30488771be9190e00e826687c710e405983710ff60f8a1f2c0f11bb601ec14c84392aca378402a86ef0f02559c00e831304cd0f8e67b838f00e10c4e6f68df7087201ec14c80550dde1e0437687c10c121cc418985311be611746f585d30c850c4e21c801f00220f941f1831706260fec6f58de906ba0efc1de955719ed559e21c801d08be118422d8deb1be637b429883172acd55ce11a823b1bca47cc67b557187f20fcc2a88546aadf1864344556d802e02e485b956b816e11546f7556981e603c4226844b088e37cc6f58ded21a64cd2238c0f301e2007c00b8439089a110422583f31be637bc6f5847121a646e2ab3d53d07c9553606c954d1bb90a6614c9565803a088214ec39d0e3a33da14ccde1052a379414e8017016e0a646f1801d0556097a14ecde1053a37dc14c8de3003a1964133461b8c361a22ab1c7bf0ad955861838de4aaaf37c40b1815f2a2f545c6f34d118882118c6f692732aae182c1898d10a14f06b48535549a3e6552405b555f85ba550aaaecdeb2aba17346fa555d9bd60c4421e838f06e2556e3b787931011556622c846323e60f4aaabd0b708c637b4939843b08cd555622f91f2aa97036403a5539852e4cfe8f98de4a16f031406490b6a58708ec6fa51cd872247328d3c38f079637d48d38de8a4cf076413351d78d6619b2063c0c7018642de6ee802519ed428e06286e883a7)) (q (ReplayFast.packedGroup 6 0xab43364369a4a61c821a9d2cf0b850c8e19985b086270d4c1b442a98c9641d2152d2dd0b690a7673092d28533079c97b426b8c7a0a42125c24b138e0414591424b820e042c4c84157881e055c2878515189d0916287951e818f031c7268e3304d6391a0abc40f1906103c2848c548283050473b8f2302ae34ea0a0c1411a4a052c7624141828204fc6d340f7a99203dc1228e7302b234d2122c14d0286347a113c5a52769051e0a38d9e843f123ca81421d821a43bc2574219868a0d5c25e946a83df0d2c261868306d9075631d85c483a7155c9bd41c18a5213020a7c55709820f1c83b413583ee046c16c40f78eca053c0b18cf8818f031c80d826f1f81031e138826d1f6d02b606491e4802f154421b4007800e33dc00b82a4814f15f42b54077805a0ea40374017802e04da01bc02d07523e8a012c39d00dd001e03b85c9004a001c0538de4800f00940038df700b255ac01280770b9200dc6f580071bee37d402c843d073602dc22d81351bda1e4c18b8d66804b01dc0038df7015a37842ef8df501ae379406c8def006e37ac1cd843d0b9233240128dd9043a519c3c9876f06ea1324a3f4025815a37846fa80d71bca03646f780371bd60e6c21e80b900ee172402b80251bba016400b81ab018e519c3c9878f0ede0dc40d7837500120c5c6f486e51bda00fc0e994a0818f001c6fb80d91bde00946ee857d2a6102b601b8deb1bea03646f7839b087a035c6f280b9016601dc2e480251bba55cc14a80ad053101de01b8deb1bea00946ee82251bc2174403b80b30172035c06c95731bca37bc14c8295087a0e6c056c21d1b2e49fa03bc0371bd637d41128de10ba2001c6fb80251bba016405680771bc902b66f08037000e37dc6fa8059046a02dc22a80f71bdd029e01b8deb000e37dc6fa80251bba016403bc0a7048a37bc05b8ded216e10f41cd8461062e37cc1b8857d0ede1e4c233928300ab00fc8564037806e01dc0638ddf015a01546f040ad9bea001c6fb9555015a3792063c0771bea001c6fb95551bca4a5c6f080ad852a08d405687970e760a72056c0771bea001c6fb95551bca00dc06c8def018e117c0128ddd015a0e1c857838f2a822024aa28dd880ef37d40038df72aaa379401b80d91bde031c02c80170b9217846f08295046a01dc39c873d0e361e6410c81bf0382377c01e8023015b0c641908de91bda0e9c55d4077800e37dcaaa8de51bea17846f08235052a0a7201bc0071bee117c0f740079bea001c2e485cf1bc200dc94b8dde806f37d400385cd1bd6173c6f085c9006e01560ea8222806f37d400385c90b9a37ac01b8def0b9e37841138de3004a377402a838f077e0f146f48df10b06344422b917480ab01c49328d78806f036401b4007800e37bc02a80d900b211d405b4055800e552c6f74007800e37ac6fa877b1bca4eec02a8df1000e37ac6fa877b1bca0e6c85b80251bba0f2c6f481af2aba1dbc6f987932ab201da02ac0550606001c6f58df5073642dc2258057004a377471c87930f321dbc1b88375062e13242658ded1be6087c22c95390ddd01560038deb1bea1dec6f280d7073642dc225863f004a37742f4917500aa02b46f483cb1be238e43c9876f06e20dd418b84cb0ee637b2056c0071bd618fc2f480551bea1dec6f280d722ea0e6c85b80251bba06bcaae876f1be61e4c22c8077957637b202acdf50ef649b2003cdf5000e02cc22884571bde37b402a8de5015a0df485480771bd210bc941939b2a560e9c5f740ad800e11446f780551bca02b40128ddd08ba37cc2be845720ce18dc31986350c562b8c6518c3f195207942c7927319c502b60128ddd08ba37cc2288def0afa29f422b8ded08a237bc0598df506fa42a403b952b085e4a0c9cd8a5480ab001c2288054800f37d402c80171992001c0568de5046a09041258de11bbe379c01e81cb00460c64191832529c20b3434440ad800e035c8ba946f1bc1001e0038de1015a379406b9174815b015406c83c300e9015614f863f0cd5001e02a8df3089a37d40128ddd000e4cfa02ad539004a377402a80ad035214f46ed4055aa7247cc6f280c7053a015402c80170e721cd438d922304324ccc6f681bf1bbe0c8401e8022853b031c1544299852a10f41cd85d128ce1e4c3b7871b2389091622d91f2843f37740d681a91be60ddc6ed421d804a377400b857d0b061f846f94209807a01ca0d7c43d0722469209ac0251bba10f42308df30e3a15f4a3340f79bd6378414a90b7087221e46fb84611be60a74aa3824524fd03d62cc85c4814f037c8a240179992007c07a8deb026a376c07b80f9002e10e42258449088637dc6f98ded0a8655bc1fc4017835e37cc18980f51bd6029c6ec95651bc206bc6f98017041206ac6ee80250d6e33dc6fb86f31bde15041858de4841308241cc83e31bed08260538dd92aca378410e82dd1bce03d46f5824504121d7cab04209aaca37840538dd900a60a6400e91af0412378c0e0825f1bbe09ec13491251bc9087607a8deb2aca37840d78df3043e37dc1cc8461048a0a64ab28de107ca087210fd5651bc206bc6f980f51bd6029c6ec80530532005c2e983e3227e08743b7871b0ebe087c6f2800b038246141b88ddf1bde0e748c38cf687c703d46f595651bc2174c31f81af1be604d46ed801f00fa01fc1818de31bda) (q (ReplayFast.packedGroup 6 0x61e0c387050e021d0c87b942705893986877910a965b54640838105165923ce74d88f31de5391e90090ed02e538e628794b29c6f125c2b78db9240a13a2719d2b50591389624b8db924021a2270cd30509be48149284e05892e15bc8248ac311f2481427793050cae3dba6ffc64d209137f6340868724cd37de2b9927c9beb03cc09c4df38d0a1a1c0ec89309be305cc2a546298b3e18a26f7c39b27c12d3e3498dfe90531104414464f8c56193a463c01d169d214611988c68887110c4284b2b87822caa123c3b5048d112e33e844a9bdb10f48e64deb8c7a082a1a0c555068137a61568e709bcf009c800404f8c56013a6f2c5192469378e31b949c91f3153c47c445f832e117a6f0c18f02e9377631590348847034c2114d9f80b253726c9c63729113496315947a9a2318dca5a4b4f8022430a5a5c06728352d1e28a9372918f0a7c46348ad818622b25a1c14329312cee1759384966717e47a94b2b88a2204a58fc0cf24312c56023910e960709b4a7942478056091c0374af98c3a48ca2b4c5690f7a1c32225c68508952a562c685ed09ee344250dc4810d064f3c254489b8ade153c6e28f6f11f1215628d88548d7b18dc8f845958b1a165435e477982f64f2a2d4c69b0b511d3e3bc8b4711361d3c9704999856229823a7c65511361de45a394d70c661d3c4cc8b43016e0ac43368a1b044a06dca6780d90f8d29863198a608ef32d0c3bc8d931b3e2cca3bccb43286a1de45a1874f13321aac0db8a1b0b56226ca0d86510c6a18dc10d866b06122c7c54a82011bae07940438e188ef32d2c3bc869b15f11de657c8b4b0b1a2c0c3a7899916862d3c59986a9162a286c2fb81b700d20bb41088ec3152a4fac3bc8b1f0aaa154459587b116751de62328778969f2c0c15c8b4b0b1a1d3c4cc8b43169e4fac6ee86c50fba1e6c3da8943167615442a78d25163d37762418ddc969f2c0c15c8b4b0b1a1a2c2d58a951436080410881e50be23b4c3e687d90d8a1204241882316563eac28f85d906d62c523a7cb430e9e15745a78b330abe2cec989855316962be46bf8b471bc218dc54a8a1b044a080487c4de19686384ca1a4b4f968650d46f2874f0aba226c3548b15143601a44858de1262602dc54a8b4b15f208941588de70bee08445a3836301b236223a7d34b169e1d3c5998de51bc62a5450d8de7168e2be43548b151136535c9708b4b044a17dc10886b72029379e3548b151686379c702846527f62c7a6f3c32b06624fdc5954de59686367e6cf8b150d5214545a74de391361d3c5998de18c6e242c6f080b69bbf084c0dd80b68e9f1d3c6ef4de19a421eb689994548e9f1d3c50d82ed15f11d3e50d8b0315f20ae49fd8b1f15f22d0c883874d0e9e1f3c3d690df0cea120c595937d22322d1c58a85fd1e91377ea1a8b429bbb2cac244853d1675376e2b891e8848718dc1568243293937662ab884a8ef33d2419787789b3f144c5a14d97a69244847734d119a22435a1ecc3d923620f5a6c9c4fd1685362e15988029af30ae48834d6781fa4ffa6a9c63d0d6935462c693529a771d2c3cd4d258ef62caa688d2a50f4133f62fb8211200933e61998483020e4bea67bc49125e61c62671c10d095d33260868186932316cc96e8990998f02dc65cc57123bd18a632b920b0c5218c484d4abb8d6a109414842bf81e60afa53bc34906d929469e193c117ee1404627473589761cd245ec0491b151c7e38f88bd1bf921aea9091ee845b23845458aa1153203f4435822d155e2acc174914f0e8e1e8c87a8a510a362ab478f92cb15624feca89890b07e621f2116ca990d3a132455088e115160ad407e843105d204cc8a7873f0e8e1d2c36582e321ea13c44fd8167047608b47804a758422295609982e294a313c4545897b0242146c5598aaf036e271e0998164932f012425d90d50245264615b82c8917f3dec78381451af5228e1ee93310c1921e6326862090ef1aec5594855891e48b425f804906ba0c64403d15d09d503d631680f48ff71c8412947f78572200a3f1c36509d51f8621e84688f8307a43e7911110aa16ca3c0c32b20ed1dee2798f7284870804102863722c508ae121822a8eeb137c930477389be04ea3b2c65b0d711d7e1a490848e7b17b478c473b80be364a39ccdb107fe36ba378ce011e55192632486f114a91cd60248f1f06bd1c7e04088bd1dee09c478a471da3de0e1238dc013003a047a378ca510c920cb452446ed822a043c45f46bf85a649d2324ccb914a1190e4cb8107020a2ca2305c0cf014517860868806886f10dc2a883f9085d177e85290a107a11116222927880cb009421e80648ba745fc2bf45b580fe3a0a077c0ef1e3916c62d487e326a515b630792a705fd15ae31883728a7b18dca7e44cb921e07e40ea44719c4a10047c8446180823ed20bac0eb02e9117e067809f8082027a0b2c10505d205949f192d888af431c409444d842238da225d1ef0711111e0f385fb2605093e2fc832f0b1e4bfc7a442198d66086491f82d88487093c11c82428457093c1218237045635d221cc62f19f90a960f382a50595103e1f5862487cb0f942078d55045a3de2207c23f0452354a1f2cf711aa208cc7b640bd806602f40c0927102dd0f8e00e801104050f0e48785c2873315549f843778c56387c02591d886eb0ccc45143718c6e) (ReplayFast.packedGroup 6 0x121448d86bb1831246e199858d0d26549c35d82b916c5244e01092a291fb17d452448eda57a2ae246bc00d2a25235600694f8919b00346ef488f87ba0ccc24290f509e2085c3d0879b0fde43dca2293bd0a651b3e1ee83330d9e4ef4924401d803a4f7a314d509111e42943144327864e3b948ef48b9981a1aec60a48a79846227e35d8c16912b2c44278928e910b2ecc43dc6bb175521e6839906b0a623daa432c0a525f2010c07a484397fe50f461148258d121e2e006919e8e7315448ce465f9dba3dca2d2c5a511fd13567e08f48820318ac08043358ade13a216fc4d31f610856006811528ed083639c8d0881434ad4050412f86220cd205ac1f9052102c607e82d681430ad41634067a39a0b62031c11911ca1a1c83b405f8232239434384c080bb18d494e405b8572083416f4059823e0b6200cc1071cdd0036006906301421aec00688b905da2192006c00d1252006200dc133056a1352006c6ab00360bec097805f00b60284031800d0aba225427790cb114e221424b93db11ad006e02c812f0cbe235405080630abe235c006854f253a02d400d8825275e23e202cc65f0a3e1ab417d800c803323b4033895300b200642c5858d12750066476878b00b2019c4a98519124a1a648d3868f00ba016c00c91f3152a493443d826112ae233412c88b9026624fc78140598f16019c4a9891311da02c44a6821506560db402f80591ade23f497a8957003602d41f985250b16017c02e891b1b9a24cc2ae848507ba466431f8e1c81630854489878b09e2019c4a9833311fa18d44328879124a3aac48d89330162227c0858e61119902c605080b100ba3a7442181bd1172041c0db82111d1521e63c584c90a490a0e2f88f10842b1e2c033895311da13c402f805914361e843e9821511fa35bc432894d0be20a0a10ac4f114361e843e9891310f22534319821490f3163419185f110c908562788a1b0f4a1d243d087ef0f1221e4231821490f30dc4332887b0c7e19344ab859110f1286e4899215042e249448d893290f3183c12c88cc8f17019c4a988ed00be016475b91af23ca35bc1ea83d711fa0cac231878b0e8e21e43d08789042b103420288b912261a6c8ff864d12ae16441ee89331236249410a848325ce0ae4466487980be016405083d50656244c02d9215124a13ac2848a1a8f17244c02f805b0f161e8c20283db242a2494758891b12660f7443c8956a42b085486b51ff87b65394398886510f6255c91b808707ba227c42189330aa64a728f2ceb711da017c02c83d708ee514a8d7c6350c66514a75bc06712a623b405a805f00ba016400d8eb7235e118c23b88fd23fe479435986370c56209432e887b12ae38741ea83dd065624cc91e84910a9603f40b592271086234400651ff80be016497851e591da3adc0338953124a1a644a6858d23ca47ce49280a10aae153c42189330abe122446690f31171479694e800ca35f46bc47651dd823241da8ecc54f24713c6e38f814519fd3afe78d8ebea39f1f1c0c281609d6f146475b5139a2720b8a8e6c6870989471604d826aa3873f9411d9044a35f017c02c83d6a34f146400651a5823241dc8c2c68705ad2a5631b929c8b2b0ccc54a45938b26165211fc23f1b09425e0dd945ea0fb01249d54ceb8922425a48bc489122d17be2f78ceb195e17f46134ceb8bee17c461145ef949e2a142f78a8690eb21d46e78ceb20f945fe3498697145945de35d8a70a2eb012c8ff5157a9da189a6f7c3db212121d643a8def1b85451615c82b715e91b1e31c83510aaa1b1a89fc0f9271544ae11282111b11449610885f71b11444e2ab84c6a21f041c96b50f98396088a877c16d15ca08441ee8f56a1bf206c17150899de613aa0e5c59d0396170273fc3ff0f0532ee652825917a9266e4cd8cba9c17382c73f4e219c42060c0c08e969c43001c0bf8e209d130ff44d64e0b9d1206140bf8e0a9f3f1a3c27a8cf49ed31ccc1394f459f3e160c8444f3d82f6067a79dc40300660e4418881af28e60cda772c53f08b20c9a726cf851c9a06047b446479b4a54d422082970c8d39f621d83ff08ce455c0464e09a1261312701c49f093a008a700cf311e8238247728e7d1e8a213479e46f19c021bc479d8e02a1a714941e74f3b88063cea861d18723120c3a85bc55b0d6942a627b850714d13696220846c9a0b369468285c49a8710a490c4d2b877a492a0f5c1eb1a8606ac6954fbd8c62169c12e86229a27116c6894fb19bda48548fe481f80f6207a717cfb11c5e09b47de50a1a2261a9a73bce77216915e62bc8f9b0aee24822bcc57912413e1e0638f23940a1aec5054ea19d42001a0a0c1411d8b0b5c15e813682830b6c0a08ec49dd7167c7754141a3120502762cec51e4604f47c3501ba036067a84dc19f20cf069c2a9817aa0374cdc893500180fa0a4c89f4fc189924dc427e8c1c9f6b28a4518850714493e8e0f4873c9ea70ccc7d483229e934dc4605851319053ce634285e4914712240b688a29e573f9c2ba4f1f8bde16347a44f1daa061a0c4aa4f198be24bda4c8c5f1132133260b68cc929aa15e49c6873e8f6306dc28487b0843f087c4844f158a264cea779c3191bee0e1a761c34925e93a6e2c893529d07116c1f84e77a92a3ac2664c16d29aa43a46644e7382da121429ac5351a3939c6852832709d5)))) (q (q (ReplayFast.packedGroup 6 0x516a487c00d121d396e00694d69c6700349704e1d801a533a70cc00d2999377e00695009b9b0034a3c4ce7801a521a669c00d28e9332600693be998f0034a354cb9801a50ca19fc00d067d2ff6006928c97f700348bd4bf9801a4882379c00d0de52fd600690e697e7003485c4ba5801a427a05bc00d016d008e0068022955b00348494aa1801a42524dac637169524a63ed9352914f18ac5a545ad8aa236e21f4c63d253902c62d680b107d241fc24fcddb0d16125c2b78dff2626127c4d7854d0aa220067b783f309de007c09b46178be24f4224fc173093e391a2d6c3e901624fec83f840f8ade185a1f4c929016226d42a883e9081e02c44da83e903b6154431a929d0b5a229c4008c0b183a30a44de8b170906163c15b810d24ae1e6c362869d16d1200635d8c0318362c3c24186950b1e0adca928801117b1e8c96b43e9801a26d431a80b10aa2376c550856f10fa02dc98983e9249611ec0dd8095222e371445e81a6954302c44da85510c6a1ad420a888b253a16b427a8521114e2ab435d8c29162e2a8455c4aad98362acc5878aa184b207a4673923319c1103e2b79313135d076e00686350c9a32e40ed917b2206331a0edc6350c9a0fac0ed840e936b24a40588aad136a2a8424b856f262626bc3588e470a9a3dbc2958dc495432a844dacaad06b202c4326862b1bfe13d429088a716ba2e8c4da86bb17e2210c55c8ba5137926d65f69407136a2acc5d2c0871cb52e8e6eb80a301a219a25aec64d29c92c2685e85ea955b02c42a98aad0ade4c4c0b8813726092ab60588415154316b427a88a7155a302c6148aa116d2120c2c787a305721a744004aad8d76501c6018c1b16c64dac241858f05724b9a20ac00d0aa61934315924d0cfa376c35c8621016e150c15881bb2012425c0d184150cd12a865f88c0b0ef630724d7ce191c6d2646348924c8c2f125c35c855302e221f41b981370c2e3dbc277488fa3f61522442d209288116b605888850b5a15449f845ad910a28cc0588ba5175a2e8c4708afd03ce16b42f890f5175e194482485228b5b2eac1998a330b721f343ea87d90f461dec5d3856f16a21ae4989863f1aa22eba1bac63d06e502c600683750c6a16b434593fb283602c44c88bf517f229044d78b5d17f605b42f88211155a1204244882317e6242c05b847b05620bb40bb86691eaa193417d888f17f9264605883750b5a23844c88aa0816302c45d24991801a4fec31a941b161226cc5868a451822079c086858d13212c269fd8cd31b9a12145848aad16263064173810d199239826e6ca0f27b6291a669d3fb16c61ec44ce4b09931a0a0c4dc4aa1a7f6303c5888a49136e334c1798e611992305a058c00d0b5a0dd431a8bad175228cca0d8485175e02c457e828316a102c6006863528362ebc2c6848514660bec3568b5109e2542c34d8b0915423b4c3e687d50d8a1e8c15980b122152c260068b510c6a0ab455d821328b6035493582ed226621ba556c58d05721a6c10885f121e64ef48be493fa5ba3b4a45cce33251d16b649483750b5a003427a890b0c6a02dc23d82b10cd916b645c8aad110a16b4584889f12ae05b42428bb105721a5c35d8ab31b9a306c2c78259127e1d5c1824dcd82da1214083910b0f361d4c36283050b1609540274d098d0a0aec5f5c25f009d2ec635d8b628b5b22e41ba86350ab21ad45568e9d0b5a308c55c8b1703d214ac1008ce08b5b18d474e889f0d762c3c5b184850b5a16345a58c18955b24a41ba8bb11116221455688b89763003427a890b016e11ec1b84aad955a2c264de87b118392ab655688a69577003415686350c9a19a423d8473016d2ab624288d712ae1aec5b18c1b05721a5c2c792e31d0d255e35d89b491db0f6c6ee488b855a47141a781cd04ce1f9e00687e7055a19f431a864d0c9e222c334489582160ba4730456ba17a5312299cbb125a50dd6476837517d62f9c5ad86ab05f62fb49ed8b0686eb23b42b5938106ea2fd45d28bf917fa0f74520868b16ba14cc240848917e60bb4991889517f643d4328931312a713742f448958be208447f682fb111f54345844533801a0f7450d8aac86eb23b42b5853312a6223c6098b610572291435582e505f60dd4586488f8666223c5b3800d149a121415c8957184a43d4a0d84f10c6e1aac10b8ab705ca0bec3d281e524821d3a299cc0f175a308424283dd1576157429987b50f3e1aac87a82fb11292aee9898c1f16ca286e2c88a1a8ad70034345864d0c561ae42d283270ad60ab47de92b70ab61bcc2298abb084a233490b909b05f6388a5d8cf690fad0c9e0ed832729d92ab65fd941b262618dc2ae8aad0a664c5c95e4a1b85721a6c3ee91eb0fda4e9a4abc58d05721a6c8c092e692a72ea44478bb08b4b18942d2804e91db23b44a6cbf10d762fb248dc10111aa1992476c359110a229c48d86512626244c9db88b911da24a2499d133051923b6989855d0ca212144998c2907ba14cc3db94e50fde23b2499c48506664c4c2ae8651126617eca728263149a0f742c7853320461ed412c8a99127f0ae434b87dc922718ac2cf8ddd1fce429448983f09237246c45c493b8d76303248dc91b114d24ce36786bb1835246e48d892997fe1aec5fb491b8666121448d8c2716d2163415c869b0bde549a48dc91b124b17ec2f68a4a9237) (ReplayFast.packedGroup 6 0x5b47d881b7030d196e5108a0f138e290a259c63707321a3c9a182ad05f61ab410984b90ffe431c40982db019e4adc0f88425a3420a32116c0b10d1e155c92681d327f6215435e84b3040210942488ddb0cb62fd409d930f045a19ec3dc872926460a8a394ca331442283c5218a4d03d21ca23dcc0b10d1e074c35e8557249a1094248867b27f612cc100865b045a215409d8bad14922d946108c051a1a1ca609982591ded19ee0ec8264884b02c435e81d327f612cc100868f0aae493442a87290f7243d49c086bd0aae13c409d887b10ee07a4212889f246e0ad417387450e7e1d1c3a487d30e5e1fbc3a586cb183e543433d8ba718024af45f4467b8b1e1a7433d848927e62ea407e8273026609340b3489f96a22d845af8b5b16ce416c95e9317259910960f48a33144229145218a4d147e0adc2124877941e2bc45858b0d0e9e2c1c0f2887690f72a645588a8b155e27ec55b8aab03ce21de09983dd1df91ee60e993fb01621af42ab88550d1e4934259872917562acc6068c0316c6306c587899b17da4514212c69d08491ca655a8a4916ca303c60b8c21162230145f792370abe38a496644b385f604648d286ad0966196a2f6cb65136e305c58889c7180915ae2b589b2864f193431583268b4b2fb460c8c0d16c6300c60d83dd0912286a2cfcb51174e2ea457e8baf14661224141429b8562440a0e9c1d30b3e26f414d8ab9183a2ecc61180b1265e2fc42f68b171d6e1ca461485a516d11ca615b80870b1e096413b82a70e520c143f4816b02da184c60a83db256516969978bb30c5653f460a86290b4a309c605858d0d361c1e2af848921e517b60e9829b1572167c4de8bf1010e30745d98c23016221dc5b481b7182a05b49ad818918161c1c2d287ef257a30a22cfc1d305362ae45d98c2301621a3c2ab932f249a2fc46148f49162e3adc12c82a72379109612c858f257a0f743f693111b310a9e2c787570eb21f2c39787ef0b6e23ec20086128537074c60e8c2301621a3c29e86bd265e2da45d98c15137a0ae41538c2702da34740bb87590eb61fbc3dc829a854f18a4212429b982a45646058eab01722fc4156863704d223ac477858d16ba30a4a4583dd288a184c7b38537053619042b182a68ad726b44dc899d137626c44b0829987ba04cc1088f0a83a70a6444f80b10b3e074c43d86bb156630348a28b63161e33ec0f484910a9e0bac0b594250bda2b0c2a587ed0ad60f6c8258c1a83a70a640e9817d01624cbc49d88778922153c7028529247a4ca40898df08b3f02c429e893a83a70a6444f80b10b3e21dc5d8887b12ae1a3c2ab924d0d760ae46068b0f19f61244175816b21262b0c19581d290ef14f435e89b2853321ec44f8877053230940b68bb10d7633ee5598b0f05d607a48a04c2592ae227c43d829910ee2ec417880b1265e1a3c2ab924d0d762acc60d8bed161e4af498a87768bdb2acc60c8fa3161d0a6643b887b113e02c434786bd12ae2ec415c8b5d084a0bc414c4425a6860ab431b842485331aec60c8b0f0bda0a6243bc87b0a5a02c47a48c2510ee2ec42cf816d1c0e02c4997889f10f6167c67d816d1e9214b434790991216123c1fa926702ee1aec5f692af1835385e12c8f6299f705b415c8697091233ea703c64d0c5647d45d185a51c0e42622d2c64d0d1e123c35c94ed0b49381e2648fc10d7614a45f68133010e381c9308e16984b21ec058868f0c6e0ab454a8bb10572167c5ae8c25084b19449899095256e12042128e50984b02c431b91f516ba21ec5d8859f113e309484c8fe3855a18dc3478eab091e499c7f150cb81a60dc284cc6bb180530960b682b90d2e1224612858f0d761f745f687b52131167e0588f4912ad15ae315864d0b3e15ac6ee50b983d20bac39e4cfba12a30942c7825919f53096612850305e216342f68d14a13f09646cc4f7382da12247b95097856a1cf260fd107181123f647e8c1e9e6b0f74244816d1e6a14e284ac16d2626157487e4f2b9e564c4a849cab32876306a7b9d331257933ee67d867a9e931a3c2ab811913222a5435a86351e923dcc294848f098a366c0bd93ac864f0c9c2d249c7836e13f44e3447982da11e283ec2f105f22882835c7cd0fd24fba82dcb5f0abe2d82825c259245526be2b789ae9ca3499c1464e4f834e01141424d0d83c60794588401b8d3a0ba400d46f18de208340a5905b07fb34341ff83fd1c9d343682584031ca108361068d0b9a1a0ff42018d0aa0b7394c82d84012099408e18486aa9f630bcc9f3465b8aae1a3c35a90770cb6069c022835d050a432418782fb2a41196e83b8d9b0aae1a3c0dd9023034a196c0bd86f78ae202da32dc68f0d7202dc9bf86590cb63ec487186f6a04706ec35a8045050e0d74864830905b65482804c17b034915ce2b991de9e93155c91e84c1098e1254249817b1e913f9e6e9814b1e853ef617e830e9f6323e40bd4f6b8aae3daa7b9c1190aae23442948f6b90fa412422d86ea8533306c14c8a469ed353ac1ae4f49a0fa0d7275bceb7162d3c4616691749d6f07a455c4eb18e360b62755c90b016d382635d8b0e81470344051400d801a3822701c00d1c052c560068b14878700341e144cb801a132a077c00d01dd3a2e006942e8ddb00343764219801a0862737c00d239524be006892e910300344404e61801a)) (q (ReplayFast.packedGroup 6 0x33246b0518385d24b6a02fc55700bd231e00f88c6982b166c60a45b18d3616c2360c0510d8116d602b85b4888f0bd42234cf78d1e33da032c39d00c902b60d680ac814f06b40535181887a460a758c1ad29fd215e06e885699cf339c758508380924742839c43129a204e2430c11910c12eee2878bba9bab41cc84183971ba91166342918119a50c4e34382cf0625049e50d83f3024e11621b0c04906c11bce32893130de619aa8cfc48327a1463e09f8f42a3030e042f543418d221cec745431386820aec2f6831319a53e767708f9d02a2374a8bdc13318a544fe359868928ca44fa8bad10b18e9456628a9438a1b30ae4a8a4d618232018c83b81fd1ac10a06140925c9f471d2491b4b718a2a3e8a27dc4fb21b22dd227dc50709f62dc288bc4532995445615a8dac8d2b1a5434b8b80a207146491750fd86964e5287dc68726463ce2879c47706e1427e23e8475213d439e34b8693172d436627b8b7ea15316444f5509f8c6e2fec7304f3599763cd284cc4750caa19aa84ac5912551424e4858eab037632e282dc4e9077a13ba2f9c5f31f620df281fd39d133202da7d8c9991c323ec2815c3dd1c5d3f0e31984770ebe0d2453b8827226e166c21b4fc197ea19aa5c1cc63117a31fa492c1cd15410df61be89248f731a4c5c141118c66155c49b834b0f721a0c088890e9f6318cc332866708ea2fd27d1c50f16e93d9e34282bb057a0cfe19f836c80b3008400f8015040601627b2d201024e0b5a1bec37d0be53d2608c91a505ae3c2e1a6833d19a50dfe1bf8519091e201ca114efd85ee0bc45064171892e05c48dd4273846a09ca75bc687057a5132758c2d505b604546694215842a0b62751c21519a60b5a1becb4b0ca21abc45c866b17ea0df43758a8d2645191e06586469d3b011c0114e8985aa0b5c1f190fa9cef143c4e445fb8be617ec728c651117219ac1838bf52a161baa550c2bb1d61179e2f38aa09c9721543368e439c3a0c3a477c6bb133d1a961be85748d4722e433545fb9cb61a8c35d8a050bf62b82351ce431c961aec35286a311de17ec59f923703c61d1439786bb187a278c0438cbb04ed23be10085f30d3e285c15a8a7b0eee07a439f874b05fa3f0c7288519220e23ba728c69f05fa285c0908ea322a62974529896b021a507a725c6bb145217ec5c74e438c6a2d2a717c2b9213d2e0e34a8697170538a631a94fc9c0f1aec6544dbd8d7627925d6cbad051536b6086918e8bf31aec5a045f38bf217cc35d94a69adf218ca364d6183ea2ab2686c55702323eec02f84c1092a2e9267dc63d23e931a61a282bb0bd9218e069828c901b20344318dad074e36f24d6c9ad0cd930a612c80871c8507fe0e581fe984b1aec5c74c2384b23902610c49b1749307e17e8b50983719941dd85e88bf3396c2fc48bda9aa043445e87468bf302c42fc85ff1aad305e85791e70d7130561a1951c8cb3107c8e0865907e1303ea32811e8867025c2194c0d921e4ed2601caad097d30062cd849321b102d631d80b497e3166c2ce85ec90f742a443d4a3f8de228fa5b2c59111451ee6008835716ca530434685bf0d061ee2088c11120ed2fbe257810713a52fb645c866c97d31aec4b54bbb977613ec5de4bb3a15e19925d8cd6f00864cd42174baf85a6534c2e345f38d7617ca5d6d02b05192d9e409836296cb171c2e08357121d2d6e3428b5a96c338c44ad4b5d841252a42e34b5ba78e17025a8c2131667539470e8370962b2c243364b118b3639da584c47b08e711cc05b45f38bfe17cc53e4afd86e210846bf4af1a1c6519255bc503207e314255ac015215d2aae2fc8d609237193448d4a99804200541014a49990a328c92b8c68924b249452485f51aad296624784ee94931aec6514459801e116450d49258d76506247ecb33124a2ccc47e4a1b8922153c50acdf101d6152a4dbd469240a54a24d9c6bb133526c65018a14935b034ca3649578d1e124434448ef94d217ec63e48eb8d7628da45cc475113f11f405b487b94b213ec52e48778d5e19b21ebc3d71eca42b22f6c11b0bd916862f485e508ba1682147c637012207dc14748558d66199a3dccb1509891bae329837d0bd1196e228871c8bdb044c011459f8906043445c449989323a2a259c485282a453a24fc63504150e6612a8de8845b18d474e41d3a6b217920c3cb09241502c605881d3073202c40e9822d096617b424f859f0f72061c1008ddb17ea124434790f50cb6194488093231a2d196e2a784910d1e208c72382a30a964c3c37545ed83a602c496480b103a60e640e986ab03a643d4172822d030e12cc3dc865b270202c42cf85ed04021a3c09d887b10ee34343bb82b50e7e1d2c60f940904c60c1c184817710aa4c8c112931328422a3242ac2a31a2e4c749878e4b1c5e382c74447b9a5d6074a394c2b90b49196e5a88a99133a2bc45b08b5f16b62d9c15b85a584b23cd22cfca470cb625822b5c62b23e912ce47081d28963157c8794187845a074c058868f0c6e0ab425992eb030e123c9338de9051a43040218204830f074c05892eb0d1e4d0c0c38de924ce12c487a41878162074c11684b30c6e2d2c29e85ed0b3e4bac1cc85a52702077c94b8e23027215ac32d818705721ca417382c30e8e1c244e381b7020a4454600472996162c349bc8478830f2bc45b0905b020a) (q (ReplayFast.packedGroup 6 0x39c0c382fb0d6614a45a58e529ba346e49b0866483a7192c0e98fae9abf124c025932f06b9061e6af81869b8f4cbc00980212366331c25e8d7e9b573ea45184d5f8c6616742e241878c661714342859b030d353e73590451fb6374c7a182711de23dfa687d07120ae36ac6e9435386a6046c1e14c019e820ea47984beb8d0e124c0c3c5ed05b1039e92480e708421a445f582d505b61a1c342924d180212e425e80f51ca618ac325818697d7039c21086910c5649345f584b5097a0b5c34282bd057622045a8915697d7108407392f50d5614a45f58b330c963ebc08d94e512192fae2948bea98d310bc3788b6e98031a4499148759d7e35ea374c80d26c219aa2fdc6e92019115e83e82ed16d1114689b914681cf108434880e705aa0b6c15d811b1bf64cbc22884bb063231a425e80b10fea198c22b830e88a3039c16a8421265e3c3c15d86850d0e41cc6c388b7249e12fc26a86b30b8a02c482b84510cca0884945822b0bf63f9a228c451226a32e20f5c6f11445058e56f8a9f15522b9c56b84791315039e210932f1e1e039c0258f392851039e21086ab0a523c3c5998beb02361cdc43a40bd9a9e34f46e38d0f1b6637440b181eb1abe14c407380bc97d72ccc729811b03ea30046fd44d597d6135279cc1f5068a37ea43ad18b10e93c3e93881f104270ab431b8213218e06f45fc80dd051a46843344e53916e17bc0588beb24b937ee669923e9b0f23842944beba6e2494a599d18509851ba66c383a91ff9058e6d98d0f0806372a0a5c14b1fe20534783414b82c6052c78745cfa1461ba405d8e5284df3bd4781826f1bf5149e29385cf0ba24162293cfeb0b9a3fda210c4210a4e4c74104930f1542378c16c868517d5149e210810116660c1c47084f50a4e108470f908305b602c48e888a720ae00541c44ebf9fd60e747f749798f16188a37cc2fb061d108675f8421263a378c5509249261e01d417282fb05b20ac406a852709ea48041328ccd1c62262c4bb898112f217cc34b86a7253e35e2210c4210df23ce489a83629e733afc55088e104421be415184f50a4e02c47f280b108420c2479c4f7fa35e27da79ccebf154223842108d93044213d429390831c3a3ce237ccebf154210846c98221061a1be431992ec9ae70dc46f1819d1529108675f8aa10442238427a85271b2609946b984210162363c37c8f7f1fcb19b431a83590c923efa7bfc8e10a4e13d46b9842102763dfc1ac927b00b93dfe75f88e10a4e13d46b98aa10442364c21080b120ae3ce43288fb88df33afc47082b11efd10861728ebf11c2149c27a8633272e171ca528d7f288e1a142cd82d929a610c421087f50df217cca494f7f9542099427a85270162363c7bf87f51fca0d6418c94470c6a4d8460d4fe58fea42f47df86490c6a10bc332955101393efe838906d076a36ca7bfc6910cc2198c8198f39a0ae11441c58f3924f9363ea5c85fd0be62f846588ae904b201a46c74d73a0e6051a11fc23f1efe35cc1198fbe847f3f9411f8faaa4f71084a6d8e7897ff01241af49ff940e28244ad8bff13fd49c66f48dfd05a93afe1048b33a4e22ccc2918ebf059a0c3493d866b06c601649b092838fea02c293fd057016149f68dc845107161cdc02c4ebfa4e22ccc291927b24fa18cc74482bb040602c400a8ebf0fe949f693d9271061619b293dd13524e12cce59992709d7f431c1c24eb59d6a08cc75f4eb59d6a04fc78752798d662d2a938d27905f613d42939271027639e293cd27120e6054a938c2d320e6148c0a345fb9e7218fc2fd8a8514de25cc5448a3d14ae29e4936c58f114549961f6854ca4bf17bc92e80b0849309246c2503388420d62805c6bb14093fee52386bb149d09267fd83a9201508de8198249046208dc6ce42499b0a09247f24fe79fce418292ed0711ba6415c1d48fb9210d414600f8015023d36ae1d491b9210d21d6101802103a24d8a406c80d10e9369e024804b05b51c5e42f87168bcf1a0c2f34da39b4e36ac1da83a71b4536ae6d583a920a1494e289850119054926987820905b54906987820929520b6434384c2a47f17b416b5239a4be4a2c35c4fa9826629ba60ecc8902662e6a605ca5707ba29e25ffc10706623ea498546f994a2302c4de8bff183a2da40db92ef020e1be282fc1331729413612c8ad2973b2e740998c8a98db2de4531821118d9369e82f8da7075e4132841d08305b53d4e2c68f52a3cb12448f2831b0a9548d68a48b52a45b1aec5aa4335892e0cd2913c5c50d06130a912c6750959488e92c8ca89b171a9c408858f1b164fe2815c4852055488631d9456a42f2feca8780b6a42b0bbc442520ba5ae31f28ffcfbb00ce0d5c66351fb8b1e1f3c40192d305664fd28f9c58f2a4d479e7e1855aa3cb1244a46800ea3bf1cec75b51cd83f20d2c0ea51cb894a4c228e0c1e7217546ee34986a690bb165c42e51af826628028d3c52b1d6d3bce03a931d261e4f926fbc2b914e92f7e2c887f6976f2f7c4428bb69b9b3adc1bc8cd297e318ec2e0868517e136963198d7f27621564a4b4bf1a76237322c4c6bb167d132e4aa8bf10b11075697e84cb03aa1a1409a4b119bee49ea47ec59716210a6e31a829a8bdf23f42f740cb819636926f9cef3288d1a063408df2960702ec58140a7887e029a8c0c0c923013ac60648eb09993) (ReplayFast.packedGroup 6 0xc7e6a088dd1a510c4e0a88ee2809b01340b082d3059a0bec02f869106263b4429584b70096123c1f490bf04050c4e026816106260f8c31e8b1486270bec0b0805f009a0b4c708938908c1051e3488689276a308204fc09f028e0edc1d583b11b610a5682b885f1cda1c5a11fcc011a8107168e787ae82c30c2417d81610a564e24080804d05a6017c0e281f70c660d8c6bf866708aa156c35b92432a52481419a41f78bde3e720e2c04d059a017c34881c503fa07d42cb823e838b0bec0b0804d05a626d41f193890a5611c20b0c309009a017c16681f703f207f4052885d252e07d4247810105a60bec17286910c660d8c130946d0cce5304a7e93b301721adc31f8ba5291e0d5434480e3240e162c2dd81c50be60c4c3d781610f8e06144de85f713e107160e28ffb0f5e05843e38185137226742d889a6838b37540e1831f0f5e05843e3802f035a05446d08dc31b2236246e48295038a16d218fcbe9062507de02682d3059a017c348834306fa07c40fb838106ba0c7c9da4381891e1314359946d0cda199c069842486fb0f8c54c942b0d6604dc1aac667291e124a1a1c04d059a1a441a18d9b236624ba1a1c04d05a6017c247927909890c4e52781c312e5093e5f489728387340c42483971c1e001c0e181811d0108fe6618499004508669398ecd1d95070e74883971d2506761d48fd72086070c817409f828e027c1d683a51b9d027e6db83b320dd01666db8fcd2076070c812404d85f6017c0268059099614ac5508639210a0d0c1aa8cd300460b6407488fd0b81016617d804d00b20b6418982bd00be18d494e852b026e23dc35b885480b30c248ae82fb013e14ac9c48aa1044208fc167804d00be18d494e88551ae619b435b8059033a104427690b51a4a523c49894931c620df4505409fa65e013618482fb013e0f94295804d043247fa026c09f05b20aec11082a3013e0b641f282fb0a56013425b82bb049e17bc54a92f9098d093e04f82d90576088434286510bc9013604f82d90576088415182fb07ca14ac04f82d90d0e131435982bb0442017c1278381135a01321c0c2d9057a04dc1c08cc6849f17bc35980b10cda51b423180d305220404127438188b20e04249c6b714b10f9617d809f05b20af41f2938908e30c24230c1371cf10f9602f809f05b23adc15d82bd0d0a1a1c17d8691247a13042618179214a1acc10c873b044202c4022829122ae09941b28309026e23dc2ae8461047e0f9428b88f519fe144c5734461884633345b0409f8612027a1a9ca290d7628c20eac90f0d11027e16782fb00be1a44249852b22da123c97e811b06a6118404f80a50166075474580b12aa620321a9c2fb092614ac08d92fd0972017c247916d059e1a44745882306a617bc92680b11bc611c40708eaa88e3118c151824f849e098c063424f92b6281450389fd1412282c0db8471049d131e12f8f868927124c550822105f64e2411f94db22ba017c263864911fa170a263cf2f1b6605147c7449382364bf402f848f059e1a44745848f22ba124c84484be8927123c42a86b709d1108e28b85131501017e02f80bd261e01cc03a931d002206ec84d44219e7e49dc69e43c3822a0b4c1e141938162051e7df8147074e0ea46e941479b960ebc843405f9b0e22dc02f40e78aae15641ac405f81ce02f40a38d7f0326046402f8d5f0981064e6bf80e700ba0d620a3c0bd0aae039c2ac835921aa1acc09c8193028e0c761b18665056238620a3c2390616051a11cce4310a9064e05e855701ce156486a813909ea064c1698e790ab21acc1868420832702f42ab80e70ab20d64a5286851b49039e07380bd0a520bec8d2852281cf124c21180e7017a22dc0c991a509ea4a7431a8b510d2235fc058831d1f7e368c8908a990c92092411c8d0e863b0c7432d4493817a064c07388b7234a13d46bf927e8847039c05e88b70326469427a929d0c6a1a446bf82d501620aec82b831d1f7e1924110822a832702f407388b71afe064c169911309ea2a5454c80b120ae46e418386e8832702f407388b71afe1a44926806309ea4a7454a86350162415c0c982d90d0e0aec33d831d09ea3efc32482211b1d0c767dc865d21f5064e05e88b700c61a44073924d1afe2a5494e80b1059e13d482b86350cb63efc32490ff04c63b046c740e7817a155c29180bd0ab2155c35980e7042a22dc1b6831d09ea1a142cd8ce7175e2e9409d80fb032639e210ac6b329761714342859b042910860dd946c81cf22dc05e855714a21acc5a5925e817b108407382fb017a14a492040bd81ce0bec29480bd098e012c07382d30842108c2608493265e35fc1ae4423884202f425a80e7098e0b34169923d0aaa108c1a28ba509ab04ec0bb80fa884746cca1494e506e20ab421191a12985131e21080e725fa04e405e82fb0d2214a426a932f1b8e2fac26384c11afe4a7454a85ed25f20c6411092830cba198c2f485ef1a9d131e21080e7017a0bec29492fd02721acc25e82190162131c3fa83191ba1131e26a8529226a39e205ec0e7017a0b4c17d84210a524cb426184c70d061acc1b68dd10bce394a05ec0e705f6135407382fb0a52039c2108e6b00ce0b3c08d8691249a4bf409c8187249e12fc9978a95092602941fb80b10926415c687871d237211748638fbf19d60ebc05e4e6b8842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31622e0c04d0c6635fc9ce81c123cd144e54d821115b905e633985130d321a6c5c3401998be29e45c68c9f18f6278410881330031043e16b82d9252e077c17285c1265e043c1f18a9902f20fdc2f385ed0a52170c5a384fd14de32345c389db1792510c10885fb82da3d5a2e1c5c315cd17b62f991590d76017e2f592d30f9a1fa402f850315aa2f1495e8c728bd7140c64045e789aa058c29485c30b8a175c2f287cd25a63b4c5368be313e22e7c23c8c9e8bcb1d2c2f28b8d193e2f4c63d82b90d3629d22f2c7e90f4e179495e8b6f275230ca2f2cb5927522f222ebcbe5191e2e844f984791941170e6418bdb192e32b44f48f73188513563dc85f30d4e204435d87cf0f6607f4969922283fb30f463e8ca519222f542e189e2821f07d40fe8aad09aa043a2e2ca7914de28c44b984791479170e0b692aa8b831a4416e8326838316642e0400d83ea07f40068aad069607022e0d289009d16f69d48b5887730cc41dc45bba0be320a2dac9f1191a327c4a18caa8b4b27bc64d8c891286329a2b2c9d113b6495c4f44215842a210a289c51317c515565f189f1191a327c5cf8c4b0e522bb229dcc8d18de312c3bd8caa85030a046584529988e32c45f089ef1736326c57487291911144e4f88c8d193e312c2d28aec89db049c8278a1a82e33dbc0b844cb893643b2263ce0f29ee001a25fcb5917362a7c5c692bd1741126612c83dd1e41124e2db92850b1a32ca238c58d09064ba207fc0ff11cd11866538c9b19124d6c5cd4459869a47620a3c0b3028d00ae2b28e8d1aaa04fc77440258056009222bcea11d3d109629d86b888434b5c8ba43fd8b1a175a1f4cb8b0787250c5c0439d8922153c08c8a148707153c71b8519135d0c9e32683270d710e062c6834086fb16343fb43418a1e121468a43238aba23e218fc3331dbe0c8a16ec55523390b6e9458fb90cc90a2608d8c0285032f8412c8ae8849331c48268bc0844341941454215842a0884635423184be4782110c32d0662311a10ac32f066230b20cec0b71eca15c49324147871a0f4202fc5030a2a30ba026c04d00be1a440ce82fb041252a403a931d261e01cc06a80d701b20b640098011002a088409b86870d0a426c900821304be170c05980b1042a0e1c0a342158ca24c4c2f5829b1206137426193891c6233344be906912fd084e14482910c62499a106ce4d1f0a411c2be898283d7410c80782291fad0676924804c80b33cc41c88f36809b0164026909300bd03be6548a7f04222e4a02cc04d0d56016204fca2712be28a451287b1143d016602c8635013e0134725805c813f03bc02c804d055a0834925819d05b60b5c89b809f042610ba0cec20d055a016431a80ef267a06740f58213a3da305454c41eba4960e04217419d841a03bc02f81eb009a0672106c0ef00be0e0c5fa419d85aa1a1c0ce40ef80be07ac026820d05ae0b54023871b01dd08368d3805e81df03bc295880683d701642aa805c833b14ac8e88015292a064e8ae84e882831adc09b8a58821f2e94a6086b31f75016602c804d0d55027e6d3873a80b30df404f852b009a017c02c84b7063e35fc54a942b05b50166026950b00be01347b2809f0a560c3c561810f091e431c4098bf90d22064c26e90a516221ae498986890c9a0aec6fe821300b20b440ce81eb08ae05041fe894c83d701a410681eb0462085463482378d762daa118c5fb1b06346c6a28d811a0221346be421585ba08446838d491a3e060c4e041eb9a6a34cc1188d30833b1bc40c3ca570d76294a02cc04d0582061c05885ef106a0164063819d1a1627f20c9c48f028f13bc08ac6b70cd5027e026805f021e027c6d3811523be0b5a08ad4db091e044c40383412111027e02f804d061e043c863881317f204549c4950b013d045624784bf09d21acc35b8668813f08dc04f410fa2ba3b1204fc3351ce228fc0f5842104920b74715404d813e08b4026409f809a027c0c9811505f614ac0874115999216f48f8410f80be013404f81470326043c186886121aa0e7416c8eb70e76011483394c6821f1a4408781190229074e0fc8bf08327017c17d804d028e0c3404f82151ac24e2429581930d6606849038e788327064c34282cd0b89064e16c93b10502406c47e85be813f051c186804d0d22027c07383590d6a0464727409f80be01340e982fb0a56051c15880b1013e46dc14a4147828e064c02f839d00be0bec0268193199214ac0a383c305b2435475b873b008a0c2484d43e59dc2463c6e943c3999243543488115822a0b3c60694d2828f01340a38192842b043c1e141479ac20bec02f8d7f042a3aac29582cd05a607e40dd814711fa0d8c922901a83ef18c48f84193809a064c07383591b36017c08c8a95132207da1aac6bb15c907de9d68f6b02f5064e02682fb00be064c29581d3891e47720c9c04d05f6017c43081d32712064a0e9c05f009a218417d93890612074c1aa91b701a60f9416981a724f207da1f2c04d07ca0b6499b926f033d0f9602f804d0d22043c167887d02f647bc9588b4b291d074e227835506420e1c7b78faf0c3e074a1d5d36d003e0fda18fc4bb29b50c4e189831e873b0b342dd8146870346ac332404d809a0df602f835d85623aaa1aac295016105866058a88809b0c240b0804d0c722c521a1cf9b073a3e5a189c31311e5) (ReplayFast.packedGroup 6 0x1a1c67b854f1e16019c6f8924f059e049c1ed83ed09e202dc1588cb90ea20f5419f886e87ab0cfc1ea43f786c202a41fb85030bbd0fde1b080a907ee0be4054836107ee006415987b9089a12942f986a7101e1d2c2e244a58f72114619f8586889b1aec61e8c7d13c62b846488bd51e6a32921fbc7b9067e193a1b0cd0900310c365698ac715da2bbc101c5f10d9d07ae21081eb090a1b1474390a913d907ae08389de8383297c5398e8712d902a600c8f6700990066054804d05aa006499781c11d1107465408a87146228f45378a6512e62a2453c8591090612c20e0c1c1042d0066054801905aa114402381df224203f40f5809d15322434101836103a2013c1fb84a50942113418685f109f10c3618692d30faa1f5c38487a30e66159412485550b0a495c0c68ad7010e30ca2aacc831ad6310a252c4a5089a13b426a85f118de507c62544ed89da4b4c3ea87d70f461ccc2b28249283e12ac2418c3284932b4c1249031185911361408c4713de32bc5cd8ae9010e1132276cc7119663d4c62644a594ae2a14532941f15110fde3dc85f307ee128455b84fb15922eec17782b90d7607d42c792d304b21f347ee901d0d8a1294a4f43f78f721aec1fb84ed05de08dc5c98b75283e2e3a276c6bb0be61a9c40887cf0f3a0a242c392d315c90fde5298a7f14ba507c53d41f59ebe31920f5c0a900320b542288047009a044c94481f51532080c0e8804f024e0fdc276846100ba170c2aa937509fa2e1c6198bc9191e0bb412c81ea8aab02a416a804d0032011c08981f515324a2410181d1009e049c276805d08c2187c0b185d705da15545b784bf897e491c76944ed81520b540268019008e044c0fa8a992512080c0e8804f024e077c2f680a905aa4a2400c8047009a044c0fa820303a2013c54c81270c3e0cfe35d833d85f250b2186cc8f195a13cc63841f583ea0cfa106c62d21f107ae720901f07ba1892054c019013a013411281eb093e0834054830d09e2055c927833d024d0c36a8382d3086203f4276871b0a4a0994186867b04de2b4c5638aed15ae2bbc19985f11ac909be0f2826f1f66096437844ed8d2213b2139c1e50de2163c13782590c263e843f687f30f961ccc13992d284df2f8c5ac826f17911bc64f98c8f1742313404381331bf119ee6578c8917360a0410881331e050c366d58a8914ae2a045058a3d12e61c7c0438259036e0c3470d40a983d6127c026820d05a610c417280fd0f7217cc054852502ae1a9c408880f0f9e1e743a5842f05120e7633d85c48513292435d920b25c902a602681eb093e08342f987b905ca153c1ce812707b6008418d828909e21a9c408880f0fd61d2c1ea80a90dd3161c2e2c6bb0b772b8c56a8a9d1bee2a9a2c3c5f30d4e20443e781e51da64b4c70340a98d76328c5708cbb015232921eac5f30d4e20443f58f231aae1aec53f904b146d083631594fd20a214941b0820d071b11d423e838d10320f520f5c04d05a610c417280fd03d64cbc31a84770a4a055c10685c502c60b7c23081e51dfe3f542dd857b0b0e3f647ba85e5a18e15d2230c46119362f840b689ee8b8b055c29287b90be61a9c40887cf0f3a17142f2867b0d762b648858acc8cf707947698eff25a62e722f2ca4908421aec97245c58f7217cc35388110f3a1aec52e92d714d1083632683070cd107ae11282d305ca1a440f5852502ae0c9c2e285e683d7013416982e50d224bf408d81eb041a14a402e85e70b864dd427e8c8d191e3b4c2f287cc841b493425c820c8bcf058c294805d03ca179a0f5c11b05a64bf4112804d05ca1a443dc81eb041a193c2e285038bda45640f285150a062b522e2c2e50f72193c2f985c48c9f19ec2efc5150a0629a2106c62b0c9a49343c586210c4612f412f802107e2177c8a5864e83d71ee4a838175044a0134169843105ca1a4427884bb097249342f385f30d4e20443d9867b03fa07941838d1703d60a8c84c8751078a08320fec6bb03f919ee2f986a710221fac7918d570d7629fc5298a37257a29c22e2d0111fb652e4114914b20890b7e2e28a80841b15d410682291e2638fc7ff900505be40522d2c1e50b4a124a31ccabf110a2b2a312c9e1010e30ea2e0d247257916967698eac84df04cc108826e80bb017450541d784464d640eb804e894321ec5408a6f09e62992217c6bb079f29ec5298a5d2832221206fc0df08fd0cfe487833e85b31d2c2d442178c664e747e1405d94f22a244b98a6f146228f43948a568033006416c849f00ba0134292809d153234b48d19187007a4264856838d08fa0f3a0a3c6bb13c5043e31c89ce813b3ec4026405d809a47641a58cf680331a4416b82d905ca077c94b804d021e10bc2e083e3153204e425092890a4a055c30f805d08ee18942eb80190b4a085c195809d028d16960ab867a828f18d40a34217842e4ff43cd8be121ee169233dcc6717822dec62a847913a1175e2eb8cac8c3f077c34883270bcd135665985f1151110be02681df05ca1a443dc85c107c62a6425092890a4a055c26a805d0c6a11dc31285f30d4e20443e7879d0c3e0cac04e8147886e10bc1838e44813b44bc02181470139187e2f9861f042e16e432dc6bb18c1187e2f9861f21ae2fba312c4770c4a4cd420b8d9f07a113560ef832709a918e62f989ed110a270a30fcc5d25a6)) (q (ReplayFast.packedGroup 6 0x1aec159cbd7146e2ed45e58bd516aa2a9c5ec8299810e0f7410881e51c7a41747d3428981ee0c9a0fcc63d17f607ae93580971281075617882f9143d044e0898b9482c7058c4f741d1988614246164163994e326c3d88c6a8237145473b41138f622e32087cc9f18de27c4081c7b1195502d65438a31147a2a245328a7902c2282c04fc69b0b221214717405d809a1a4424785191bca046c0898dcd03a900d621286b480330064728804c803300641f4805d009a2a5431b82ad016a0e7431f803502ae043c04f82b3104e08c40818b7b170e2e7c5d08b6f0666120c2f892c482070ae4081858f02c617c46468c6f1d5a4f120b1c83b07ee1e8429d410398e2323c65984d50906040a087c231150a07445188a3d1bd60ae41ea4103842216348be409f85322f8201ac019152a0ab41ce863f016a18dc026838f00ba0fa43dc85f3013e055c08181c1102220543d9810f093e00d40b1883b17162e3c1e189a0806b043c1fd87b90be60704407874b102a1f7c40887b30f3a09a415c8035107607ac16a403585de0ae42f987b907da00d46a88dbd25de322a087c7b90be6070440a810f02c620ec61241c1867e1a9a0b1c6bb1725043e2f987b905720bbc3538811102a203c3ce87df0e96043c41d82890cb63a6c8878c84821f1ee42f982ef0d4e203c3a588150fbe20443ce810f07da10bc9778c86820717cc3dc8a95055a0e7431f80b50c6e058c08181c1093e0af416682f91b15070620c922c82c71aec5ec409f87d217cc3dc8019152a02d41568637009a017425081f9084223ac0e382dd093e11dc0b192b70c7e070415c809e85bb0b746ab41f98d7629fa05ac2ad0c6e01340fc8999016a350c2e3442f9aa2221462444218b1e164454141c18d8a1c443cd883b038110662f982ef0d4e20543ef841310763a6c5ee44138be62edc5df43ed98da45ec1714163890a50fa033cbe317922f945f08bdb17822ee424184f30c2d01761f4801900ba019c54a8637265e153c156839d08c218fc0b1829908260fb45c38b9f134a2e845b78b8d2502228a209c4d50be2163c4f88c8d1896228c64f43ed85320fb420983f710761edc2da4413991e13f42eb43ed995a0fdc655429997c62d645f285f107ed058e5408163147907f611192972a09019e00c805d07d21ee467d82250c6e14f4156948b02760e7431f829900ce07f41f686bb17122e4c5bf899f24da2daa1f6c2b90d760bbc2f983ed102a1a9c2f5858f0e220fdc649848918fd0fde2c7887312510fb63ef883b1aa232a20fec7b903fa2e645c58b6d13422e5c5b28b8083fb45642f982ef0d4e20443d981fc80cf177c03386bb14e229fc4b58a5324da29a214cc8eb245a1aec5e58bd917ae2f1414c8bb487d30064326839c87ab2a1c5378a65094211c452b439d817a01321b0c6bb16e90c5635d8a2885bf1aec61f42dd8d76294c534859514f9071e35d8a5c828f28dc90a8bb482071aec5de4035956e1ee43538d571022203c3ce87b30e960b5421081470f3a3d8425480350f66040c0e383e9171d071e15c805b22360ae43ce875509521fdc18a83370ed21c9c16e816d060a071c12d42dd993224b42c942d598c231644e5894318a10b3e35d89a8859b12145e142bd8d762f52159c23118d62a144f78caf19122e6c10882b925de0bb460e879b0e960b8a144c9eb14ea275a139c21129c5058e1188a3102c629e209ac13505aa07c46fd4179a2764ea20b1ca8714de25cc2c6870681ef193405ec8b9256d02a65e693a9178d019e539896d147229ac515847914f501768e680bc8033006434382bd0152013402e8067265e05e407b8162846308c45c38699173d08c634d869d1919058e15d82650d221a1c41182bd0a4a055c23085d705be058c0f2823105a23c4454c8d9f234508c67d58fb304b2082e5f1821116b105e60268551041637c420c93350826434a07bc0190152013402e80670f724cbc348868710460acc2928157046203dc0bc845105f217cc3dc8ff10d4e144c40892c7100647ec57541798f720be40bc40f7867e03da118c1570a4a0af409c85f30f720b9416686a71022203c3e7874b01ee0e740bcc5f30d4e20443ce87cf051103de2f987b902ae1a9c408879d0d7629745388e8712d5019e15d86850d2208c48ce82dd266a104420b90d280bb02a400c83d506c2017415d82650d221a1c41182bd056604e4292815700ce19ec13785a503ca1f543d1853b0be213b407e8179059a2a646cf80f684df2b4c5638a9f15da2b5c57783330d3617c40cec48323e505e60f2826f1dfe3aa401c860b1685019e5408a57141629bc5328973150a06dc67c405d80320aec02e836104ca02a41ea804d0d221a1c41182bd19ee153c785813900ce37c41679507024e0f6c1f6819d056232e406a81790cf609cc43782ed153d05e65058dab0e3d01761ea80a900320acc1b0805d02f10c361868ade82f3055c0bc405d87aa0d8405485290b86017400c82bb04ca0134348868710460af41598f0b02720fdc0bc84f126ea13f4599944305a2541c13941798a52170c02e85d70bce163c0bc82ed16de2e1c5c683dd26b90fde0268f0b0d0e0b9416784c309e2179a1eac0190d221a1c41180a90f720fdc1b083d502ae0cfc2f987b9085e1a9c408880f0f9e1e743a586e905130a2435d8c61020e278a1eac04d057a) (ReplayFast.packedGroup 6 0x7560ea8511270507c6079868883ab2cc427f8b0e8383099c110419d8d3e00320bcc16d0a6905c640683d30161058e6448c9b19624b3462341418aa24722096c6510225046689791870519043e6238c9b07ba32c205ad06b25a502a635d898280cf4d443534019a1c202da006c019045a019c00c800d0aa62a52033c067001a013445c86511bb63f0204ec5531afd019e00c800d009a02a404e810f016a231c04f81370232055c033812d040605045cd85f1173d050611882b9028232bc7568c8d282231ba0a0c2ed0be208442c88140825b04b45b78b7b17362e848cf8b86825b08c415c812d196632bc7568c8d033a31ba096c2ed057208c4108812d0b22050413782ed0b4a053e16c87cc828331ac6448c1d090644e2096cc4d1962323c2388c708233154c08c88d1092247649d6814f06563c2c1e583bd02d623940ef9297246619ec24987cd0ea604b410185f117c62e7c86c8aec825b0cac096820b02822a7c5d082590a663d3c8178d910a82409a0a0c2b904222bb4a8a8cb2825b04b4789410f813a02a400c800d0aa601345188a3d14162a1c54282b90d3602d404f8a8907aa096408c91d906564eb4785816b11ca0c140ef87570f96124a05ac019082a0032054c019001a027420a809f016a055c087814105f21ee42f981c1101e1d2c40887cf0d7602a20a0c7b90be6070440887cf03aa104c15e92d526122a8c1998aa4821f055c3dc82b2816b00640068415013e1ee446381370be60274026811911a23d248ec84f105ca0cac78581c111ca204440781df252e1f3c3a585b91aae07c45ab8bc704e62f72054c7b90b7602a4769828e8153058c5c7409f90fa15bc0b8400d803208b400640638d3a05e2006c00d009a017684f8370801b02a400c800d00c6027402e8a0b158e2b4c56f8aef11522ba424283dd06664f4425485f10f362bb487b938e80bb02740318019001a02a40268691021e02d402e81410406092404f8c4b0be2311a04fc3dd048a2e6c657809f18d5092664d85f1193d080e26a8cb0828305041018c4b16de30ec6168c47188a3b4c34d82b9090a44b2101c14104b2080c1ee8245173632bc63582b90b221a6c2428d98848b17042d2420399362e3464f8c5f192e0bb428492090e9a16a20a0cc4d18e232c465091ad27a5018e3488326801b04642ab800d00c502a600c822d009a006434880a9021f194408990fb11721bb4335830705ad02a604e8019028217cc054909305ca043c5b88c250d760a62087c6bb021d051e31b9216821f0064054909305ca1a440268289013a0b342f98141021e051c122858d040616a42d8874d0c7e1f3c05e8ed31151080e2878bbc828f1a5c0e08147051e0b64407410f821e2f52054c09d059a05040ab82f90f7217cc05486bb04922e3a054c7b90be6070440787a70e961aec05481470572080a054c0a902c70ae40b142cd813a050418a869700320b3484982e50d76297428783ce859b0c5434b887b05671aec19e83ce85332e443498248851f318c4428c3e828f1a5c0a38bbc84932dd44428b6a8407080c4428c3f070230d2101cc4f293e29520f8cc2505721aec0b1cc7d14ea328a054c0a917a9050604e80190232155c8f8863700c70504804817b27164eb4021806282830f8c97e411b959e2b2c56892c706f9044e35c93990d4a178a006c04d023233242ab8d0d0a32003202ecbb917c62f045e98be104062f9200cc01912161a4402e84970ade37fc989804d1d56127c4cc8e47100254a202ec01912160174328804d1d562fd4a0b405d809a006475582b1104e0172087d0e718c2328c6488b8f194a164415c834080bb006475582b1009a11f48cb805d1332089448583f50ab62a540f8811b016a043c0b1858d061a16940f287cd0fae1fa439981410226271495e89f2822709240898485057244c20a0cca10c4a524208dc0191d5601344cc805d0be6050408d86bb067a27244df89e513c61a4c44241418d760064112804d1d562664158847d232e242c1fa805d0282156c54a81f1073a0d940bb833d059e0a3c1e1869705720a64278824511520fa42c68ed3090244b214cc5f30b0e18e45608ae50d9e2b320f8c2990d760acc4d44141924a099a02ec01900ba15bc989838280bb0064485805d0ca201345fa885506fd017600c8177091e1a44411804d1d5601741a3851908fa0a241d5926702820fa41b282cd053207c44b989f1134a27cc4c589ef0b2210620f8c1f105aa0b745cf8b6f173612fc54f42dd83e20fb41fb8ac715de2bb416e8ade87ef0fdc2c782590832312c64f816d2559106634d82110be2216476943f799663284108816d1eb616047ac43ed988e32bc64d8cb1050208441ee8fde85ab2e546558c43192e32b4573821107ba09647ef41f182c229e454481f114150a665dc8be3147a2d644d58bd317ca2f8414c8aa8859b123c1d582cd073a1aec4b5898313c6267c15c82d4873b05dc35d828f059e0e741e143e98d223adc265944c87872dac5c48b9325a22a721cec2b905aa2b8c56090ef15b10b7610883dd0bf50b562f981e505aa096496992990f990b560778ca9169e495476942cf987a32445708ca507ba05b465d8f62851f294c5388a7f25a228120f8c16d1c2d0506755804d0a3201742478691073a0a3c6f48dcd03e21a242658023064a0502166c2cf0756))) (q (q (ReplayFast.packedGroup 6 0x9649f6414f829e3b4a186cb93212e32a216bca9d2a1a2b9215ec2b5056e287a13cc2b90b1a0b520ebc0671aae019c34f800d03ae1aec570899b187a278c15e8cbb05ad075e033869f001a19343158ba30d762b844cd8c3d13c6021c4538b8f03ae09e465142dda1ce162435d8ca5171e328c6488c7d057a0ad42c891a885af021c8cd42d589ee120c68a42cf8e8216a2166c64b29c90af64cd8b3f21762e3a14ccfa30fad0a3e19985b884eb54848274273818239f2132c13f1dd9070602081c08417120c459414d8ab635fa077d4651a0902a608e91d8813b2c7c187406780ce067404e82f719b5027617880679c3e52ec6c98e1f013a1a34033863326ae526ca5d819d04ca1aec57a8b9316d628a45c48a9d25822d5204ece1f013a52ec6c9409d80ce4df405482b5013a387c0778697272e1aec8bb8a5d14fe294c5028a3714fa121424c409d813a019a077c06726fa52ec0778e1f1b2503be34680670d3e06743199357272e02a42f980ef029a082c0f182fd1f89082e34f94511592071e4cc8eaa829b1a5c353824510221aec5668ae315b2053455340efa976387c9cb8223015217cc1aa81e30d7603bc7d6414d890a2f7a054c06726fa067434f80a9121226647559376815317cc0ce80670c661a349ab93950d2e1a9c408879d06561aeca5b406780ce067477e82f900cf019c05483610152019c0e3820b1bc6261415693972976088c0ce814c841702a40338275272e52ec11185f3038e082c4e6897f0422078c7d6420b80ce02a41398fb104162f9c2888c2a8417019c9cb80a904e609d42f9869f28a248dc0f187450d761c8c3c48bf7293e082c12942798422389a13ac19d00ce02a47cc427384e6378c4c2939700ce02a4a5d819d0d7629741568223029b1a7c0a6427384e64e5c03380a916ee17cc3538811222209d491b81c684eb1aec56642739c3e17cc9cb806701522ddc35388150fbe52ec111819d14262ca43a782111d3618fc1398de3130a09e2139cb19131e18cc5478ba3010e38fa054c27300ce02a434f908b13323aac27d427384e602a49cb94bb044606742f9869f04ea0ab46f18985051205344af4289821a0a2213ac27301524e5c2f9827506564e52144d3071cce1a9a13ac27510221a9c33986931b5a268a13ad1110f3a338c254895f286e25da139c19d19b602a603393972976088c054827304e909e6156939704460a8a13ac19d049206742fc85f30d2e1a9c407874b033a16a435d8b0084e74e5c0ce85f30d3e141c4848993163a285c5a08999272a084490c8de31c7e021c549426f855a378c4c2814c81531a5c9cb94bb044617cc28786a7102244445628fb117d217cc05482ad1bc64c7415140a9848a1a5c353881122222b140544067a1fa067409380668147035c148406780ce18ec0ce869f1bc60ab413784f101463ef2137c0671bd24d646f1931d055a1aec0ce869f04de0534514426f8d3e06740338de3263a37a49ac82ad029a1aec9cb82990be61a9c40891110d3e06740338de3263a09bc8c1896a84df37a49ac82ad142e053617e886e81472c7c22f922680cf0674093814d053e06742f9806701461aec9cb82b104de09d41398ab309fe3aac56a42759d564232139c1e3246e1d14391872f290a09e410894df010e30fa137ceab03a9028e033814d05621aec5238eab09fe29a2033c067014608b635d8a9c8147019c05185f30d2e1a9c40891110d76460c4c14067845a028c0a6829f0be6078c12286bb16d6267c9cb80870532019c13c42458d2e406491b422da0160c542f9939722fe1a9c408872b029a0ac431980a3053e0ad435d896b14a629f4755808714d209d412a820314fe1644401848929fa29c2101c64d083d028e0ce82b30406053435d819d01462bd44c98b1d010e4e5c1128b4104220c1c71d4203833a09220a6c33f04de1aec0a685171565053613785f304e64e5c10186a10d76078c1168c1916c6084491b82b50e8a1d0439182e3029a094a116c20304e6078c9cb86bb045a2dac61f82b504221d0459d422d84de13fc101827303c617cc0ce93970d7613c4346822d211a267c2478087121609144118b93295a226c5c483dd1c5a3e9c3648d46845b078c2789397246e1d14391872f0f1208b4a6f89d5048a094c4f3889b075a0ecc91d89dc845b4e5c04382770416094c1088c7f048a32a412c8bd684170eb41d98f468407067413784f1272e18cc13985f30d1a080c10581d50512123c35d8af513262c3c4858211010e208c11687870fa209143a794ad11363a6c59b863f07ba2e8c71e42458c6603d432687311bfe520a116c08709e209143a7889b166e0f74116426fa72e06742f9828f05661aec4c18a9d053209ba159c6bb15250a3e9cb82730be60a3c0f186bb053242843538811222248dc5aa42998d261a5c5c8428f833a38240ce93970c6609cc2f986bb15ea264c58e8b410d2e021c10886a7102220543c287df048a1d3c74d85910c7e1764334836b08c62cc4204904907ba2cda122c0f5232e0cac122422d845a102a144ca8b0a222a4a139d39722fe067434f82490d762814523896b1452294c043827305fa108c72a902110ca098a139c5f309e209be35388112222460a124c6bb142d049e17c8efc823b0474093424588c63d1a116c3a50811082e58e8511160d080e58985111681) (ReplayFast.packedGroup 6 0x2ecc1e943ed87da0e541d78d5a881b0ccc6ca81df06e253946f48de308c618fc12a808127de252420644118be216342ec40bf817e4002205c3910fc10fde208944e87db3e2c1d18d5887d7198446a43e98422261a14ac52305290f9e31b83d487c71ebc1f183e70286056469982351a610f9e75a8d85046a36721f1c3e5028605646a043d5a25e028c03a402b80560c4c3d787c7049a08d409e8d30879f3a5c6ae813f1ddd0e2e1c5838901663a621e1c06707670d4484243ab8ffe0c3a1d2cfeb08923fca1d0c9ef17c2326c087828102da3d8a1c1c38314ad0e762638d03072238847a68e211c2a3a121bac55106e90e662af9198869318cc23b83490ebe45c49eb92f506f63f0a17bc68d08ee3a9c1a4875f14ee305490f8683121e367c5d8423785ee08da1c1c2f316410dfe22594470b7d0da6831800c831b43a40c6436193e60434638435598de04344f8434f95a604344c541e59362280c0f28a90863f001c75082711d75045e08b834d20ed0c362ab9127027210c424a93ad20ed0b7e08b845885ab1f3c9ec4221a81a0e020ecc1d9044108de17c8a16840f011c103422d84020cfa0fcc9790c4e116c05b419da2221d540fc41958d3e003404d40b58c5e47c405a81948137049c04d40b5837618bc86e80b4832b18bc86e822c813700d404d868f23a60672091c5590856065204dc035033a08dc3f381230616026a091c34f2266471204dc5590c7a026c92d81a301d6048a11bc035033a156434f85ab04020bf411b86b51366337a13cc5710ec908de31a819c845b08b404a80b5816a02da116c559045a230a091d4bf0246004ca5a422d834603aca5e843502f507e68a78d672299067601a85ab009e046c15681010c6e0ab43d68e60823708040274035833a00d205ac62f1cde0f9a01ac1270be61a7c00680b5265e00d205ac11b016a07e411686bb2a1a297415a86970b1e2b1414487450e7e1f4c8e586c4845b54345f441f9816a046c47783610b1e1a7c0868289088e3ed205ac0b5006a046c2c7860919b61a5c35d8b251602451416a81f9166102d608d80b5046e08b4a86900a846f4fa435d9462816b046c2c780350b56336c34b86bb15262c945808259228a0b545988eab053618fc4cd80b4823700d408d863d23ea046c13c8237006a1aec63289e717b222f464081f99d56242c0fc42a983be0e62147c63d0aa20fac39c867d087239bc584843284f3046c3a78237957600d208dc035265e00d431a823704f2046c1aa81e90d762d2c186411b806a16ac147869705520b7c326829b1d56229c56482890d4e2a9408d881085bf0ad434b86350f8207a435d88110e7a1a9c326829b1d562d2c5c18bba8553076c01a428f806a193414d8eab09f60a241b04279806a1d3c66d86970c9a0a6c75588a70d762c945808b3104f22d0211bc38311de0ad411b898903d20a3a11bc38311de0ad434b80350d7627244c189a906fe07a415490ab214102f63b09172806b16ac34f800d0be602f401a833f03be08dc15a82eb0e7a0b7c18f86bb25ee310218fc64b29ca080211bc035046d02f601a86bb163900d62f98127006a0cfc05e820103be1aec18f853d073a0e8415a90bb25ee1d143e985b9065e02c44da836887432e44989831528c64bdc5c9439da8c61cf218fc6370d760c7c1ce90bb0e8a1f4c2dc8333136a318a1cecb4b17210da61ce8ca8863f1aec2c6873d0cf20ad45ba810d063d02f619f81df0d762bd41008a17017a26d45a040bd8d2e163492c821106d21f343e982530fb220549a985d90d4e18fc1d080bd016100d62f9838305ee0e0c19f81df11de0ad401a828fa5ee1aec4f34035867e077c1c1828f11de0ad439e868f00690e7607b8200806b1aec4f2862b0c9a4c4c6ee803506290a3e17b833f03be0e7447782b521764bdc3a289cf0fa60a3a1cec33f03be23bc15a873d0d76229c4f243838d76264a0e0c1c129690e0619984ac86ff267c4f290b913050cfe19f804e86fb17c46a843418a9e479219ec2e723810c56325891285bb153c70240c98192429a153c1e9054d0b5e3158f2a84971a2c7cf42498aba15e2122c17d0495075e17e88cc80bf068c98d81a6809f17cc027805f0c6e34840bcce1929c9017e02f85f3009e195434f800d062a386202fc5f3009e1a7c00688d702f20b7419e824903ae079c35d946305ae4bdc5c9805f04890cf634f800d04df0bf484942498e9e09bc12442dd91ae019c0bc82630d3e00341a082dd26264edc19e434180ce1a7c00688d702f2098c48583f5067b1aec4cd8ae1187a32446528cbb257d0c565fa82b383763ef2137c2b30d764b5458087cd228a07d612c929883af0af480586bb27d229fa0bcc5f3009e1a7c00686b90ae202dc0dd915f1971053e17e8cb8809f013c6f482550d3e00340a7817904920af435d8a3729ca18fc3268a7f0b1e15b20bcc0671aae053e34f800d009e37a49ac826e809f075c0a7804f057a402c0f493e90d761cf453f88a714f9013e0f386bb28c64bdc39e82c30e8a1d243e9872f102e16cc2dc858b0cde19d419586a709e20c54027931302f215bc92788a703e905e6989855d0c5232545ec8b9302f2279a027c30d187e2794027808704aa23ea18ac2d7114e2b8a0a7c69f001a092434f800d03ae0acc0f286bb16022c744c98af5010e053c5a088a70e9e)) (q (ReplayFast.packedGroup 6 0x3dec24fc43102a23aba249c32107620a5c149806b1fee3f743c98d1322860fec6f382a10f0510c67bd80610861091e2288fef087e124c3c9879122861df436e82471fc2034406d80d71c763dec6bd83ff0f1a3abc218c15f117e3fc42708430848f0ec42288fef19ca0a5c1498ff71fba091c71d83ff10e23e940e684a51fd2012c24c8d7b01aa127c1648f7a894b1fe4423852d0a6205f40bb8f54893f02cc18c83bf00460e1c2ee9464893321446f342479fba11447f780cd1af63fd41238fa504fb09f49444493876211447f780b908ce0ffc71d80d128ce3f821cfc4511fde3fcc21f83b100a638ec06680d1019e3f84a338d7b00a23dec2288fef087e02e43c7881f02be22fc7aa92631fe101ae1d8845128ce3fba029c4511fde3fcc21f83b1017202cc03c806b1e0e014c0d986e50dde1e3c3e1846707f6100c1ff8fe91fda4294296856709921334180d21b1fe101ae2288fef1fe610fc1d880b90166124c7bd80d5073e35ec7f08027060201ac36c879928cd0c061808d7a84e735ec0138fe108a23fbc21f83b107fe09cc474826904da401c24ad2891fb9124e24984c90275124e7f981ad00f211447f7843f076202e424986e5280a1e3c296846707f60ffc24a4493876201446bd88db078a11ae7f88155054d0ec62288fef08d63fc41d88ff488e33abc0758fec88d70e3c2288fef016633942388ff5076a0e9c6bd8fe901ae033406a831924363b547f08e3b1ef60e1c26484e109b63fcc2be81ad1e0e014c23582971fee124c8fb446b88a23fbc21f8079017211aca0283fb07fe14b424ad0a51fd9124e1498fdd0cae1a02238c38f08a23fbc43a8feb072252a47f440eb82fa06047aa80eb1a7d118657c8fdc88a710c4783445181b20374154444d917e054426f8354886b022c0be817286ab10c4757430190a23f82164c78d1d5d0aa67bd8d7b117e0544153d15d1d5d0a3e6b491488137026c57b41dd9d56148a0e9c965020a284a081c1dd1c0502d62ac868d1aa5001e5f18103000e02d44f8863b173e00345a681d318de53f464f816d089a45320e9cb9f0206001c05a8a87001a2d34173863b0d1a1ad44f882b9021a2b143a2873f0f121d4c0e98c9f0aa232ac6259461060232340b58eab0ade2664a948c2707b60cb47be41d3820627c45cf8a8705ce2b1439f875302da4532081c007016a040c0e98b4c8207001c05a863b173e47c49108c6f19564f6c64f40b588a632ac1478c9f000e040c05a86bd18de12146578b9f150e0cf43a387a3242603dc613410393e20a9c637828f0206327a147c007016a18c414794fd18dd0a3e2298caf000e02d41478c4b09462e7c15c841508a2118205ac453195e32cc1538c6f016a1fb45cf82b90552114400382ad173e0ae4164882713290b265cf82e928110aa66578007184e0cc45a894e505ca18fca0482a927dd02d62298743016a2e7a153ccaf08a6001c29e8c9f0c6e47c44f8816d229a2e7c3ab8743016b0cf45434007800e02d49978c4a816b114c5cf80b513e22bb4655818d810e03be0829183036e0632003c45318de02d44f88aed173e0ad40038c8d09f20a9a003c0b506aa31bc1648caf000e03bc65980b519562bb45cf82171d56309c14d85050c7e2a1c173923717c61d1c7c1843481df2bb41648caf016a0d5463789f11956312c0438eab1332309c2328505065a502c2574007859232bc34680b506aa0b044f88aed0c5a166423c8c4b10ca021c0778006859302d41aa8b9f056a0b04637944b08c20b2462587450fa611c465984799d56193414d44719296309c1ae882688c30fec6378355132a0b247e8874708b316dc22bc7a3244911363ab874323050a9e226859e816b02d422b8cae816b2e7c1538c6f15da235c659800d169a0ad405a89952a36405a22bcb9f15da235c6598be304b200345a680b518961a343199357193e098c30883dd150e089481682e7084a08d47ef42a78d1e155c9268aed016a312c0068b4d0aae32cc5f18b9f056a096417f82a71afe32ba05ac4570ab2264405a44578ab22bb46598be304b2003444c8caf28964724131820119b9114e0068b4c88a3079c543444d83c62a1a225c831032a2cb21c5c3070d450e262a188fe847f114c05b40fb8d061a1407d4059847e0e2402c8f4087130e541cd8f2c847f3cdc79983a71e51007e099838f08960e2ca2383891f72007c09c823e889704ec79b439989120e6218fc31f08ad112603e91d486870d0c22483a307363572224cf93076a356a1a7c34f152d111ea7a84471e4a512454b4447950a3c9457442f385e60ba451044339e1a453a217c2b50422437c91b428b8b2e44849b141ff83fe013458541ff96be10cc602863305162abc5d3842f03fe301c719863f0c9a08947598a43181208442c88259084a2d74a88824d1aed10e615a85b10b5218fc3a0829b03be013a145c433180a0a2c1568e331c3218ec3368eb310c50a2e2198c050c762e9c15a842f03fe301c52185a90e9a44443aa82c3237a077c12a841f05160aac737443584b251748a744338b5602c20ffc65103fd10be2178a4283ff013405887370c664e5c02594e503fe306a217c2e716bd10960f18d6c86870d0c6b14423934a2a7c9018b6e857f073c15f442184f6199a20cc04d05f9068e0d381a301d64d3a039c13b0a3a01cc00881368827) (q (ReplayFast.packedGroup 6 0x2cc5fc8e3b01aa35ec5fe8fe1000a00b42288fef0806025a01bc005005b1a1c672826904da02fa004c00901aa3dec0168feb09ba13947f881491e0d00b601b8fe9019a38ec01984511fde100c2648ded0eda1df436e80f0801300dc7f484511fde35ec0648feb005a137c7f88715001238ea016c4c9006e3fa42288fef1af603247f58ded0eda1b74016831100ca02cc45f8bf917fa38ec8038403041d032626e84e5029502fea768fdc806f00dc7f884df1e0e44a40028d7b017e04fc75780ed009212ec0dd811e806f13c401b80c91af500de27880050d0e0ec42288fef01ae03547f08f7b0b0600dc2758319077e52542e486b70c8e3fda01bc0050d0e03cc272944c801303340678d7b1ef6032c0044005800a35ec01b80e39fe203260a58159054d02f667286b48013057c7f84005806e3fc400483b108a23fbc05c80cd01aa38ec7bd8583000a3fa420180c902fa06140c08eaf1eaa03ac0ba8fed0a5a10ec05e87f88193033471d84511fde00147f48403006e3fc406a8f7b0b060ec405c88470dc61e642374005800a3fac06b800908a202cc6728319077e52541c284e323ee19aa002c0cd1c7603547bd80371fe200242288fef017233940648fe9007e00141fd83ff1fda0c6c772911d29de0e242968f55030206a4097816f01c62092097c5830df61c340dc400588a23fbc21e80d51ef6033471d80371fe200241d891810f261e443b7877d0dba1e3475780f1000a0dbc26484cf08a503c60668e3b01aa3dec3c68eaf0172022c078817d030214b4068c1751ea9032606a8f7b019a38ec1d884511fde02e4201803323021e4c3c8876f0ece1b74301812f0726022c78384a31d5e05f44a34037801211447f780b9006e3fac0688e3b01923fa42018ff508161e4c3b781af0d6e149a064d12901a238ec2288fef006e3fac21e8009016635ec0da8f7b17fa3f840df80c8841f02cc5fe8fe10f0609a41368494837f0fec00480d11c7611447f783ff1fda100c7f4911d016606d47bd8bfd232d06d60da80be81e302e43c6808b088611c2068c009019a033c05f40cb89be051478340bf9ef611346bd403780120ec42288fef1daa13747f48ff5017e38ec06680d11af620d47f0920d0dae00dc3f28fed266a172430081950c0902fe0048ed51fd20ec42288fef0172100c05f8fe101b6035c6bd80cb037e03c47fb41bf888211a2078c6b70011032e7bd87910dba10c416440bf80123b547f484511fde100c67280b309ba0a7c38e83c51af620d40648575006e11047f68ff7266a14fc8fb400988a23fbc0598ff3087e00242be8f7b01aa2fe406d8d7b1c763f8405f80c9876211447f780b922d6126205fc00900d63fac05984511fde3fcc2be8f7b17f238ec2bb8ff119ca0fec1ff84031fda3fa47b7921b1dd634aa035c0b308a23fbc7f9857d1ef62fe471d80db00d63fb406480bf0cd503260358fed016611447f7857d1ef62fe471d80d51af6036c7f0843f019209a4138826d1f4a3f7457c92331fee182414b880b0c8a1e5a064c0b308a23fbc2be8f7b17f238ec06a8d7b01b63f8404bc3b10f0602b436f406b88a23fbc2be8f7b01b63f840598bf91c7603546bd843f07620c5c1ff806b1cfe1b7c36d876f0ec215fc2af83de80d711447f783ff076202e4134827104da3e947ee92330c120f843b0916e80133fcc04b8feb001238ec0358f7b01aa036c01282731fd9009606a8d7b004e036c7f0802508a23fbc21f83b1017202fc23388e90f22401c36e878304d209b423040bf81b63f8406a8d7b00f2015c2288fef087e0ec405c80b307f6100c0538fe91fba0c6c14983f30c1202fc39287270dce4c840d88f07240e3d5205fc26d0526015c12d9269037e3e9444080ad017e06c40d98f5501e23c1a056d143093101ae03c805708a23fbc1d880c9004a11447f7843f076201dc6bd80d71fc20a4c7ee806b0f261e443b7877d0dba02b47f6831707fe15fc22283df09a63d5429691271e0d02b62288fef014e21c47d281cd041d029e1fd84031a260c6c7f4407780c206d415440259fee00947f080d71af6036c7bd83b108a23fbc404878f0f7a029c45f815109920d52012c07900ae11447f7843f076202e40598ce5053e0a5c06580c90f261e443c78f7b22861b74372881f01aa00940d98f551af609cc78380271fda03c421a83fb080649847f4871321822202004c0971fd63fcc0048ff31fda01fc0678f7b01a23f8402b84511fde0ec403b8fdd0526032203bc0d1019a11447f7807704fa00966bd9007004a3e92004c00900ef1b643cc8076801303447f084511fde10fc1d8800928cd01de1d884511fde10fc05c846c8013033c7bd80cd00ae11447f7843f076202e43c9878f0ede01dc056881f001222fc7aa836f0992498203bc0d11fc202cc672829705263fdc7ee861d00ee413c1f9407781a23f841498fdd052e3fdc0668d7b08a201dc7f7409788a23fbc7f9843f073e091c7f68321092638ec06680d11af63f8414b829300d63fdc7ee87931a26450c03bc09708362be47f4900700ed124e7f984511fde10fc24986e30f3201ac7f080db01ae3dec24f8d7a89273fcc1cf82471fda0c842498d7b01ae03547f08f7b052e0a4c7fb8fdd1a2618741fd90cd10e21e342a88fa51d5e41e40e68e9c8927091c7f684511fde10fc2498fe101b6) (ReplayFast.packedGroup 6 0x446bd80270176002c7f780091ef6198422a8fe1102612641fd91e2804b002c7f7800508ea02da008c00b1fde47e40048f7b00221d44757401180163fbc1e48fe900123dec07e90b1222600442ac80251fda113c5fa8238804b3fc40018e3b080238e435681d0802303f40048f7b1fe2050c78390b10006481c0d2400380163fbc001842700123dec016819b0179000e0048f7b005a065c757819b00163fbc0028ce5002235ec0ac80291fe22cac7f5800308fe113c22a86631fda3fdc7fa8fe10b9a22b2001c0091ef60c2c0058fef00123dec01681971d5e00446bd81591fe22cac7f583c71fd20c447fa838f027e3c1c3b983a503223d54014807b01ca3f8441a80c30d82000c70e852680232d4401c400b805a00447f5843d00ae002c0048f7b032e06440cd8eaf1eaa00946bd813f02b23c1c7f88033005e3fa41888029061604ec264883500c900ce0d887731fe500be6bd80c519ca1ad40228005050e10ac7d2929b050a09fc7f0900729ce3f72012d12f00150046005912f001600247bd80251d5e117c891863d1af60044231800519ca00bc20e86b4805f448c22f8805085900960128d7a8023002c0048f7b19ca00447578025827e05647838ff109c204ea008c91f08bd002e008800500163fa402a8d7b004a0ed47fa4025805a05f471d800500163fa402a8d7b004e3f840128fa5200e46348ad806e804b00b40be8e3b000a002c7f480551af6009c7f080c1009600947f6831b09321b4c36e8b0301123f74134802e804b00247bd8e3b000a002c7f480551af60ffc41a8024805f07347519160805b00247bd800503790096013806f0da61b7406091950115002e002800b071e0ea403a8d7a8017002c008c00906163dea005c00b1af63f8471d80ad08061b7c3bf87930f0621c4414826904da3e947fb8fdd039a2be41308fed0c120ce2005ce3b080600cc0168011007a00ec7d28eaf1fea16bc012802f1fc208f443881ed0dbe002c862402f880600cc01780371fd61d9c1e2833b094e3fc201bc0091ef61b7c423817d216100be201803300123dec1b283111e760cdc29387631bbe1dac7f98ded09a6132409c8f068013001403b8d7b00123c1c09e88191d5d00b600290ac80133fd400480771af611ac01691f91fdd00b693084c924c644a43ba8feb1fd23fcc1ca955b1bd9002603b8d7b000a002475781551fe2476c8948fe91eaa3abc8b28ff3004a0f341e28fef1fd604e40bf84c91bda1dc43878eb0804b001403a400980ee35ec0368005800a002471d80cd055100260048ff3000a3dec2288fef0afa10fc1d880b9004a119c3ca870f1d6200b475780051ef600dc0be818101a100962288fef080600947f4402d88a23fbc0048ff3000a3dec2be843f076202e40178185012e3fa4012941d0115009601b84511fde02cc1fd83ff264e3fb2002c00501662fe406d8e3b1fc200b401286df01662fe471d80d51af6009c01b84511fde02e48fe8e7f011a3fa47f683fb264d00960208eaf01662fe471d80d51af600247f9800507621dbc09f81591e0e3fc40798139017e13247f5806b0afe0092020c0d501b600dc0048ff31bc23d540d88835000a01040e780b317f238ec03c80d51af6009c06d8fe108a23fbc0048ff3087e0ec46f385cf0da60a5c14986dd1fee3f746fe825f0c3a09a473f8fec808302cc5fc8e3b00f203546bd802701b63f842288fef00123fcc21f83b10172401c7d28de70b9e09c4369829705261b747fb8fdd1cfe02340538fec806f0024002868708a23fbc296803700a23d542a386b30aa2010471d818103063dec75780d501b63f8402980470092401c7d282911fd209c420189fc80a70014296803700a23d540208e3b03063abc004800f02fa1a146728c0e8083002400286870a5a01442a385510d66003c2a68f55006e05f40678f7b02fe3abc07680412a0e04941688cd305760fbc0e04051806e05f49008004806f11447f780091fe610fc00283b1017200dc71d80611ef6035406d8d7b1fc2014c2bb806b1fe23fac05580bf1e0e0144a7880c91ea90146013805100f21bf437f91430dc202bc6f382a10111032606a8d7b000a48040c7813f1d5d02fe0799324815700240358feb1fe611447f785771fe206c40d98f5524c63c1a029c0611ef6036c06a80371c7600247f980bf0156014c1398feb004b00947f640bf817211447f783b100123fcc21f80371c76032404b8fe9000a159c26480bf01d503263df879508d902fe0048ff30166132426984cd06023faa04bc403283a211a030c0091fe611447f78eb100123fcc0d684511fde15f421f8568806f001401b80f3026d00de06780cd117d002605f8061012e3dec00280cd1c76047c0048fe908a23fbc0668e3b0806035c7f083b1006d01860048fe9076211447f7817d017e035c0668fe11c76100c01bc8470dc61e6441480c88013001400480971ef603c42288fef017201846bd80d7019a3f8471d807901963fc476a8feb00ae10f409781491d5e00bc01b80890db61b9414b80c882930f2c987412f800a05f408fc18124023d52078c1ab01d737d478340cb812e3dec00480050d0a33940a4947f1e0d018603080be81931adc7fb40bf812e0024002868519ca51fc45f4097801200143428ce501aa35ec04b8fe928fe3c1c0a5813f1d5e12ec3558524812f))))) (q (q (q (ReplayFast.packedGroup 6 0x352c1ca8d4c81073e5c7c883971ac5018628c851f00c2020c64b8c7b001a2cf404289e1138e2e32042c51f001a2cf428c8c7b0d1e155c08886bd19362f4c56f932f249a07a41868ca104c609645c6813304023bda041c08311ae22e4042939d17ea19b2042c51f001a146431a8633015204741e5834124c202148bc82fd02a502161a084910d1e19ac3288e468107020c24882df0d7a044428f800d0a321a3c20a8e29118e04e4032820105fa3bec6d58085264608f2042c2b1215a4c8c11540838d7a044428f800d088d0186997806080c74ee49d440618a3e0184041806311ae2e82031c5190a3e0214006874f166a18ac326848900c60ae4582408585d214b428c851f010a323c2af93a9138e1ea44f991110f66044435e90bb02c607a457740858a5a146428f862b01720b5c0038085091230cc07b91f115ae06344ed40858c9a18ac15a806319120a0c5374063a752018c3d4858b0f6637bc310408380c214b428c851f190632b424480b9194e2e5405f8b4505d20b5c655858d22ce1cfc8c1877713d21af457340618a32147c0308c83010a2e5400680831689021628f858b0b1e24dc6534083856a0ba434e848910061d3488340618c1214b428c851f0d1e0184a218c33001a2cd45c3808b0aba15ec2b085632626001c118859101062b5c31b86bd055a4d0c4ed948b0972041445c8ed881070ad428f85191246249c06087450e7e1e243f786c508121834309848d0916021404182570d861122045c51f0a3201842968609170e510c04589b5025a162c062408b8a32147c030800d166a14b43048b87056a510c00382310b2247ac240808b0c7e5394062c5190a3e003459a8ad701821d143f7861304b22f22060c2e90a3e14648c1877713b60444644408b8a32147c0068b350a5a18245c382e91866510c30694310fda05ac3a1918325b2276c07e85570d7a045c9c540618a3e01842af800d16424b343da87ab27522bea030c55f0a3e01845dc92cd0f6a1eac2de4061856e0314244851f00c21af406080631349018615b80c50abe1824296851f019201844e2808b13164b3412c87b50f6e1d0c3f782c32456077c87e89ee8193157c24486090a5a146428f811101924b340b18b6f0b1e018a064c7b50f6e1eac3f793a916de2a7c95e8b9a818b157c0db89c7020a05f428f80c516de05f496687bb0e16108a062c6090a5a18dc156948b0a5a146428f868f268612e45b783dd1d2a179476d40c18a3e16444da8006817f147c00640bd92aa019a05cc599126d02bea75931e815b077c19f4089951202243a740ab827a34e2053c15104c9025e0a28f28811b0e8c764408b93e627841ee89c481130b9c5d040778b2252ba03ad21f294901be3158421083d01b60038a6f06d6293a032c00d00c901ae1b4906300cb049ca518127143a0ba4518406180c20bc4176897280c3269417c895e807300e40d14057a63a068a02ac89900cd0146334829b08e501062cb85bf2436365a01bc363230e18cc1b693d7064a104a017ca5d005e2b345ba805118c6527c02a8c610be200dc59281e7055a010401dc2251f5900de5ba8a5d00a2527c01d82fb03fa00da02ac03b00aa23845924055805e2b3431d8b7514ba0144a4f8c63007601546328057189e1aa45fb85f700d207cc1118d8904120f5202bc05118c6164452e8b7505ce0ad434d949f007604cc171874d2222200c8c184891392384c62b405594ba2dd417382b500a2318c34d949f007601543548e1f189e077c0998bbd05c6206c8a4405594ba2dd4028949f041a318c5fb85f700d23624a54820901e9014e9808ee71b2e012c8da4051805e26d45664049a6023b9c6cb804b06322bf41ad404198c600ec02086f9061e2c941728b750d36527c15a881c8083318c52e8b75252e527c8c4804117ee17dc0348d88808329745ba949f252e462401d80410a3a313c09d81331e263c141268d30808300ec52e8b75293e4a5c176800305f646240178acd0082318435488e302760f8c0cc8120808300ec52e8b75293e4a5c176800305f646242d58e23026e1afc1f1403b977a00ec633819518c22dd40068b2505d60ad40178acd1576396c0338c6314ba077c167403b98ce2dd40068b2505d600bc5668c650be606546308bbd1cb6318c52e8591087205e201bc2ed000500be01b864d1c6600dc52e8b750c5609a4630819518ce00bc5a5804d18c62c9414c92e4806f319452e803718ce00342f98b2503c60bd45de82b7084a4bdc14f8c610c66396c6318591268a52ba01bc02f009a2c946328b75056a48dc39f875329562ef2017c6ab005e318c328838a805f00dc6308633273a00bc56688b917f60d8a01bc6a90b92313c52e8b75027608942f8949f29c500be52e86a9189e1aac172803318c61a640174033a1ea18cc39b83bd1b2d00be17d8b2516ea04cc217402d948e14245204029857a0b12012c8e100190046857952127a9002e4d984468013208c151400584923d144904003802235ec07180091ef600140de802500123dec0058fef002235ec7fa8003075e0e8c7f48feb07762cac27085590c6a3c1c09f8eaf09760dcc2954003804a05f40048f7b00163fbc0018e3b002235ec01380bb19ca00a40168b2b07f6156404586df228612643318fe0805b3fd400880091ef617a42938a4b061620d2014c0031c76) (ReplayFast.packedGroup 6 0x119432a8eed10263cca062c3b30d8e01d490f9168817704144af40b9a5d618cc34580b9144628bc2c88e330c7e0e64a7d8a2681734bac3198ebd005a0dac34c91f1138e4ea409989690646135a05ac7b90461014e0829346805b0134507802d03fe28cc1798053006300c49be80b080a74d54520402d805a3fec01880531482155c28d848f03261302029ca21148e14240268a0f00623fec0588899081e02d2016c04d141e28840298a41005a15bc05aca45112a28ca029cffb0062155c9b2851b091e13044038319292a396c05840319ff643d47fd86ab09e202c40268a0f05e6258452380531ff6214c05a8a211cb6387c8c180ef138e292c0db8105149a1cfc3a3803103fe05942c891670d961e8c28d812b02d2290405d9109090e1b0419581e1269a27ea029c96103be01345078053148e02d61728a2121761d1c36587450fde1f7c0588ffb1cb6292c34d85ab0d3e43d4719864d09e218fc5268591020a06dc07789c70c1a05a430380270176174c2ea40538d563fea01dc63300761cdc066834500a501be0378e1e810f07cc156863b00ea01cc530817880eb0ab431d8b1480e753948d080c080ab00cc60f804180aa00cc020804984120f9a020c055161e285c0348055161e285c0208b410bee44ac57a404180aa2c3c0198a170c6e43d4278837108c601a402092c9005e01cc0248b3e80e717f41dc404180aa2c3c0198a1700d243d41b891f929ca194c57a8637166204ec0208133167e17f46a0405580660ab431b88270d522bd409d8b1d16620dc4099847508fa01545a082cd21ea4464020874f09e200bc59f865f0819015657a8a1700660ab42e48211044a3c4c78285f10482093459f8ef51a6207ec856403ba72e30541454033806600ec70f8055252e2bd40398b0f0c562d0450b8211016901ce019862b0076166470f8377133201d48b081f88077285c02a8b4115ea084459f899b040217c401d4055914e00ce03580551682285c01a8b4521ea2bd4043802f259244645988033161e2cfc4cd820100d217f40998d7500e63c02043c00d228a2bd43a7805516822a4c01a8b45010e2cc4241869d00662cfc2c787dd0eae52aa019d3970c6600cc88f80cc810f00d45a286a9161e1d3c02a8b41142e2a4c006825904c6396c59f899b040217f47db405580aa021c59f40b5871e17dc0348b5d1b11021e01a8b451c6618fc50b874f0b222a4c006826304b2183c3f687ef0fa2021c5988699016a2c3c88c802f0906451438840b58d3217dc7064087942e18cc3548b0f16ba17dc0348d9080ab00345498a171da61f343a585a915e900d602a8087006a2cfa043c087040602d49448066816b1a3432682031afe1cc41fb8417232e09ec07a4087810e17cc3a7823700aa264c0628b410d261a7c5498217016a204435384f1043e075205ac7eb0eaa1644349800d228a096418288030c2605ac0b6848107b6487459b408795261d3c11b805513261a7c58e806720ba021c17e800d2466308a02ac0b9016a080c9448054818b396c05cc195167d02d6549800d032a2cfc57a874f016a396c5a040b58d1a1a5c2c8863311324df49ab8b1d005e40ac59b40158b3200541ab8d8d0cb24a2407a40a18d1e3e24045d521044d003605a800d17b6065472d8bd4801b02d451b80251602003435488a7014244645e28bd917aa00bc04581e70216120c1108bb4816b28dc0128b01001a2f5c06886a9004a2c0406780d0801b28dc05a80e317ae03440068b00816b02e406d80b517ae03149cb40b5975603c42e480b5146e036c31980b9175601a40658b5d019235d205ac1df009a2c0407280ed01b618cc05c80b52976387c2e39497008a3442072c0e5022e077c08880ea822f18cc06d411181b62eac7738bd701e317dc51b40eb817200bc4d4810d01b62eac07580f1146e2d749c340f181b618ec076caa703c628da075c0b905820482071ce5b01b502e605c8bdb175628dc2ff80e301b62d5434b82ef0d4e204488880eb17ae165c05e81df009a42ec58040eb817228dc06880e5809a2c0205cc0db0c664b24a6080cd0171038e0718bdb175614049648bc481c7145c5d540db81b6022c5ea40db946e01345808b5517562f545da80d7865e17f40f39151067903465ed85f516aa084434b82e728c606545ea8b3b0d9a1d0440b81df0d4e019c2788f1d0ebe142a067cb5505ce084434d85c928c62f1409982e30e9a0d9c01780b996aa2f5c05c8bd525922f140998a37042217c409d82251e2502e65eb8b550c6644649648bab06fe2f141b58a37044a33f2045c19517b6022c4708b0081172d5451b819517b6518c17380b9175617f404540b98d5244645e2907b005d022e51b8b552a1a2f645aa80cf1602229c5eb80b921e6022a067cb55114e2f5c34d8211019e1f6c1fe863f20ea0132067c8a717ae1f3c0268ed3104e0ab455340a1a1ea18cc9cb87371b2e077c1de8319019a4b2405040cd85163b9a065cbd7146e2f143198bab16ba0b6c36840c98d5203165d58a3700d208240ef8b5501422f5c94b912481432d5403590f509e200bc319930106562384580810b01424422060c2ad1ade0dc205ccb5505ce02e205fc1e705a902e65d585f716aa08440268b0128c6079c141848100d23d2c12980fd02160414390802f13521e04a6c408b96022a9c49f833c810b)) (q (ReplayFast.packedGroup 6 0x219c69d80bc81e71d3c63c8c5d26aa2f4203acfb1004a2c341798e5b1c663044016863f0c9a01d46098ab100ee2ea205fc93b1f62065405f406f8c9a01ba071cec3042d037685d9234817f1aec64840bd96a628d40958bce814308442fb80bf03ce1fea04ec10b1cc902468e18233049a4042045c74f03ce32c203fc57117e901f66518a7b04222e3a03dcf27059500ce35d803280f329e45c682e71679018e31b8e131759014e72d8006809f17c47c64001809e018c000404f80d6000403c804f0ebe014a03cc1df00d6000403d807d004a1aec02a88410019014e035805300021aec42d88df0bfe145c72d807880c706540314079a3760c0a031c0010d7624e2029c81100a600943aa8063032a0002031c6d5112d014e4088755222201ec03e802500a6018c39680a080c700944348883114a48dc4274053804a1fac3aa807f00fa018c03c858b0b32184c02940638c7600943d9875500f601fc8f8922100c61cb446092291189018e03d807f00c501e63aa807b00fa03743aa872d22221c0c000807b00f2229441790531192077c05e88c080c72234914889280a71d3c39688ca8047042c01740018116038c0118935004a228407f8915004a038c04580230002228403c91f1108a03bc45d4023804a02740838135000243d403580530046147c28e80f2804701fc03d80530a6e14e433c86710cea120484890f500f2008c29191f1012220da011c55d21ea1a2c03f807d0a361ae4460863f11561cb429787590e9a1fbc17086150252244427785730cae008c1c3405380f61eec385875d00a61cb487a807f02ba050c28f851d1202018c4554143a1ea234c0a1851b03fd057687a838f0286057428d88c082bb24048f88836828743d403f84c900c6148c8f8882c826b43d403f888d0a3604d2083c00121ea13c449e80ff020e20ac0a188890ab20dca0a1d0f509e201fc03d8e49065a221c28e81359122018c43f40ff80fe01ec9cf9228813b43d4278868b00f2224c07f89190a36147448288d90002042c458809d01de23c484e8838813b01fc03c809c81ff224c07f89051162271c41c800123e103fe43387a50e92500c45840f380f601fc91490911201038e04589451256038c48e848900f601fc470853900821eec3ae872d0019038e87a84f111c2146c020802f021624f204ec465065a12bc9c88406812303bc457408b80f601e40128091013a2284467872d0eb61c24045884511920004a7e89148117009445088cf0e5a1d643f7808b129e48c420a895881170094346808a813b0274012868b0fe24d5c415807b00f201f40db81890e021d4c06ec88301430c1415c887e813b0094000868b26ae0274a7e882d106620bca01910d0e59027604e854f06e5027603d8079020a062c382879f0e8643d4278806b25b20b1433c84ab11550246012807b00f225140208091107a43ac45a40918d160094045c00126ad01c6071918907c9012e84c80b6804303fc1e74015802a07dc7f140159fc64b243188025002615aca7e8143055600840488015052202c4025803d05fa019418791351b4500863478fe3004615cc009863129fa15ac1f89035070e00940a182ab004202741468659130a02c47b4880c8047009404540219fc61a3c31881430ad653f401085730026123c1f88023206a0e1c0388025091e1a3c35b861b01e60282038c6310556009439880b11ed20594109807101a6203204ec637055a218c7554013855a44640128013069a0d2c1a386bd05fa027412140a3a2c60a42009d1030026376405187fd10960ab46ec91030026433c28c82d302ba04d486183ab06f203741e840a38a3243d4156884b239a0bf453083aa8027212c3598dd9068e440c247868f01ee004a010c0210c62169c12e80a282cb009410240138382004c0ec40a38c463a0c3134071a63a028c038415f8ade26dc483415982f621f40b9415594f2299451e84b31439054e5fa836282974e240e381568293194435141438ae602da097c4970ade0cd48248dc5240e0de41bd89b724a24a4c09b83f30c321ac40f8412d832a3be2095c69d056a29d2092d081200608ec6df411f933606dc3e4411d8be2190a08bc121225e1d440d14111938e503c017410d9af206743a6404586b20d7c022826a81eb17c473d40f1836e3c52076c1e706660b1c3a287470fa61162075c50d2799039615a869b0e961f648b382e30bb2120409487e2814f52c43a74037832a0394278937122b2029c1a5893703de1cdc2cd838d006d039634f815681c7069c897831281b7036c0718f7904823e02071c22f04523e1206dcf711eda08d47bb40d180961c62067c06914e1033615a902881974dfc1f940c98d760032062c58d067a079c2f892de8177043405cc1e705960a9422b874680eb07cc319807500e5029e78e80668107074c083810b12b900ee24190d70b221e8ca09402987da020a00fc633207e1324319803b06fe013401686ab0276148c8f880c501960dac064804d099200ec355863323e2032c05c87a922220b9400f80bb0051007e016804d099200ec355863323e2032c1b580c516ba04ec1bf8225138e04cc00f89631a723c2423283af0caa3ccc7948813132e029c73a40cb92de28b44e38a1881730134355863323e20314264813b00760dfc01684f106d602e4064c95d141a284471981b70266) (q (ReplayFast.packedGroup 6 0xdc34f8141024214940118cce806718d40368e1924d644cc019406d853602da01ac0251f79006634f802500320acc37b800e803301fc007c00f0c9a1ae2007c19500ce00942f9800f0d7601545c78ca5001a14f498982eb005e328c2c8801913c62b1445e82890e7e31f4278807d01c9006631b8ddb02f21eb40a3400f801e00d42a985470d72152424e845b00320fca007c02500ce003c1164043971e010c006400f8aa2003c01ad3a100d9003e012819500ce17cc0078db9006e1aec01a89e3171e00bc175828880db4c4c0ca8067004a05ac35d8ca315c2329400691452129019e036868d0d3e009403380750aa622649ab814b0c5a17cc4639275013e149409c807080eb019c036868d0d3e01d4292852b0ade125c0558e250d660242055c349010e412401293192542487c0ac40918d1a00942df8689057e416a03ac02500da048434f809100ea049c17e8ec680eb01b4043807481231a7c9ee812f02ad01d601280238d76008c01a40678d1a019c2a8919080db0f0c24892f30a9e238c34680d0808f021c010403f8d32082a01dcafb04222872019c2af2a4500c6288850518bd00ae0359104804318cc004802b004240fc83f4021804200240158524804300b4319939d00d60084015802505ee01bc72d91b1016a0cac01f804700120f6401884a1007617cc03381df006500ee0038a6f14622994544803b143900c60358025006217cc0038157024a17342e890131b0a1984048403182ae0bf4830402d80120094018802b007e011c72d863306fe07fc01684f50a4201ac092806d08324182036c06b0be6001c58b8ab916d217442e585cd03c602aa018c02b1cb600243198025071e0dfc83f84f50a420e3c03282fd20c241542f9806d0be617dc003402b804200943198b5b1cb60024037868d21923aac4cc82b11be619b4050934101a64354a69815f019242da010c03f1cb600240378633004a1a342e3911f004200c406a807500560e3c1c3880d08f64d040af90b680870bac850402b8c6600942e385bf00ea035490f890f00861a34341802b004200fc0238e5b00de2fd44cc86670cda0284016863f102601ac0e289b91376269c4c6807712f5035631985c7004a16fc90f890f00861a34341802b00ea03269ab81bb1e7900c631985c7004a16fc90f890f0086008488f806f006210dc23d8075804202da018c0750c66171c01285bf243e243c021868d0d0600ac0188f3d00ea00240a640759cb6009431985c7223e16fc60b921f121e010c3468683005600842c581df007e011c00480d526ae01d444f80df102607fc0168667038a18fc4ce89b90192263206ac63306390326035821101571a6415a90bb0e8a1cfc3ef874b021100fe31980ab007e0f2486883628157009434685c70b7e1a0c6d440478c66072c72d822280431954064401f80420c4c1a183b5073602ac691401187460e546da400980220d4431991f106ae0d2c037801f008e242c964936904c60b7472d8eab056219b406c80a50d1a0344004806702c2295c51e8a89141630a44b940478c6653f4346863300220d5c00f804723e205dc06894a5121e04ec07d40c9a22e1992023c4bd0d6900c618586671c3a19b200fc4b51afd0046319868d29f618cc012868d0022123c00f85c7218235c2015c04701a1007e012806f0192195469b80111d5603744cc82b116ce0044917851b1d5626641588419061d0046012806f0192195469b863323e205dc39b868d016e00445fa899901ba03b46eb8e1d01b2171c2df92970d0616746b884c3243e04e406a801f005600c200fc1c3005625ac00f896681ab03240768655016e266406a40ed819219540a940dd9612436a06acb09004a204c0a740d1804a4d7a064c6330192242c5fa866681931ae4319936f047e2fca019c0332142032205fc68f2182034410384c28003000409840bd8666079c03580ed0cee19e42db8edd0701029e87a86512626254c98986510b410076933801d04cd01ce03986aa814711fca3891e880eb0e3c14a4073800a0e3c18380a100ea18dc0bc837100e6034c0514075860e028497582e5000a00940f28075017a029c989865121664402053d3d9014e0cbc61c40bd8f9a1f5c3a5874901ba2cbc5798d7915fd029e94293d91939028631a8b1480eb001401292c900ea0cc40f285ab040243d497582e509e20e3c1ac93811f9a3f242fe930d014d01d687a800514b601ac0348a5b004a2c8c345800516e6028462d93130ca2137426c93230bd1012e035930c800b02fc002807501624bac64d802525d62cf453c81e700f218ac5a5800701ee2b7c49f80dc800b02fc03a80b1004a03fc31a8637000a1aa488c804b167231d462c940f1715012e35491190d560b9405e802503ca012a05ec02501e5012e88c86a9004a012c5978b2300aa041c58d404ba2321aac17286a9017a0c1c02540bda6de4c4c05e40059936009459e863715be07a431a8c3b1942001462f83331b2a042c7e84005804a2cf431b8adf19421acc0029423109603f41959017056a2e32002c061000a02cc32a84750d7211741eb400580c2325c2ba8bf5000a227c3354005a626001c32e8e1907b2035453c85f10009041ea06877a81ff01d4058939d17ea2fb205ec107017a316462d8b7301fe296a083cb7d18ea299c63b80ff856a079c78c40bda6aa) (ReplayFast.packedGroup 6 0x182011c03d2391002601e9356800b01ac0118057005e001487a80090a360134023802d18b202640758b38805b01cc0024009807a0014039800900ae43d4291855702760134017804701224d0c04c804516723bcc0348adb040204cc0f18d2e804700b40028073008e30da002c00f000a008c64d8025167a079c53c40058046326c0028043004a2cf400486bd192e317c018804a80872e340028043004a2cf40118c9b15be07a485d87450f121f4c15a8c97005a30ec19784651e3e5024202800711da3282021c02500f1008e043805315be2f4c0168c9718760024002937d004a01bc0188c5f167a2e34650832d056e1a6c12c8591278a31ec84982e514f2010c011402d807a474c004c00900ea0094038802d001e27845c68c9b18be0ad464b800500620cc4040402d801e002403a8071171a326c0168637193629e404a8ca10ad630ec06b8004812b54342fe80fe805b01c456f8b8d03d2009403c8a7921761d143e980050bfa035c96a8c3b0ad63282004c075001e0024038808701c600b2004c071192e2e3415a89e1004a30ec0048c5f000a0cb4018808180f236b2004c087001101d601293a300e301c403a8073004a025403980810123011c5394081a1ea01cc28d8057005e13c4040802500d6091407886f52222027496c8b7280eb01cc0238c9080e3015c01790f509e2009403a807100e6024404cc047171502460128073012202560238b38812301cc4e38081808e277a03ac057005e00945978b7d18e6274c8c181b7020a01ac3a386cb1e2a299a038c04113ba2e24082806b230604cc3a386cb019e059a02bc38f000901160238c74807b011434686af0d22015c01e8201241e073408c405780ae011403a86af00e20f34336407180e202040ad84c901350206007804500ea1a3434586af0d223384223912f052101c602286b10d1e1a4408b86af00ea0204148800f0d1a1a2c348807080af0244007804500ea1ac4346868b0d1e1abc3488209263a015c1488b2d016201c2048c89d00890206897804581660244022883f19890116022868d0d1e020404c809519da0c648df8bff19aa04fc6674095812a011204cc081005e0ebc0228cf5012b1a2c34784dd0a410206040883f19e10206347802f0746208467a40458d161a3c33f80ab016600bc05a804509ce13d467883a30495011605a80b3005e02ac022808081231a2c3479388810302440404045816a02cc055809900ea1a34347831907762ffc9088045015a0254667815110ae3362056cce1015a332a05ac83f016722e404c40b18d1e1a4409040ad8d161a3c27a84c902b502ae33f80ab015a3314274809a815b1a2c3478525015602643e283c1107d02ae03a80990d161a3c35780ab198a14ac23e91c70ccd02ae03a8cbf0d161a3c3578691013613240ad8cb701d24f2493a8cb5052232f413888a881371a2c3478156813301d443b4095805e145c6794091876e0eb4677408199da0ebc67a407d80d60a74128407b801e2cb203ac00f0d161a343488075055a111a03ac2ad0d161a441ae868d0d1e08040ab852519c101c62238cca805f011c058401780d600bc2d58017016201c487a84f1066200943a780750bfa25c488a8a2e80eb43d42788331004a1d3c03a897122a602e203ac0250e9e087405d8a3a80e316ac0588331004a003c65689f312a21d3c0448a890116178200bc0250e9e003c00b836113e632b41c7802f235a01c4544802500d61d3c2d5808b017a0b2c62687470e121e8c9a3910b02d616b40024071804a003c035874f06c2323c71a807a802f00bc012874f21ea418c278851d22aa01c495c8073002e279c7ca89d8802f0ad46d683330656044464080ef1862020431a8477002d01c65c98a2f170a079c03d402f804a1d3c0078c71139e43d48aa802f0a3a314c0888b78805f00bc2d580b1004a01ac3a78a6316f20cf49f180f080cf2fec02ac63728b23982021c74b0ea646f451e802b16b100de2c685911961008e39f948080271a1c90095212919003e0098087001d004e010800f804a008c1168013006e0c2c00780330c6a398201bc00f002600cc2ac80250d3e017c01b81a102f603e4021812d013618d435a8eab0a4a0bf46744043824647c201bc00f0026156402f8037004a4cbc9e44037801e004c2ac805f013200cc012869f01d2026c8e48025215a0bf466b8cd1028a3302019c1bb21c2025498d88c28047004c0128023222e1a7c0eb40238026008c0dd80328047008c05980339c324ada011cbfb0d3e00d2009c025001e010c2f98055071e00140ca90e7006e004c011833f068e26cc0194023804a077c01985190045004e0ca804321ce01540128012806f065404d869f025a112c353881122221e747ae80668027004c67d80ad006717cc01b803280cf442c593404380aa194483a8042808b4844022405580aa18dc156810101420cfc8998ff880ab00940ca806701623d4435d819521ce01545558ae1171e0bac3538811222248dc53d4067969618d4021c02501361944989800f067e0c5408d91330c6e0ab495b886302f1008e24780be8033009413a83f8801f003c2b78037001e00642f9856f00ce065434a853d004a1aec4cd80228033019c00c833f004a077c2f9800f0ade065434a8ab700671aec011c04300a9006600780190ae2076c01980250ade)))) (q (q (ReplayFast.packedGroup 6 0x11f4001806280130dc400480031bb6011c019802f01460d6406f80d901a60154a6189af0529002646b80470066009435e84910a9e015c19485470026255a003c0792655000e46b826304ce07346ed80b72196378a000c033044a003c00180010c6a246a001c001004a00cc003801b0b22002401d80710112028403582b90006005c0054009803600049978033000e1644000800900a60d4c15e8f230082096404c824f0042157435b8e7300da376c00240218d72005e31f856c801300040128033000e01ac004805904221a6c04c80a70199002e31a829b060e3982004c06b0066001c000863503c600240308077051e18fc14f8050801300cc00380c500420022000c033000e0094000808b030e02ac033809b001e3a3c91b82d90e7d000602380250002003c0054001801200cc003858d00021d143e987ef24b216dc2f885ef06560ccc0298041005a493c00788d7000a3c8c95e80168003002401980070b1a0094000801b004e00ec0258071011201ac2f8869b057216cc89e87cd001e00dc3a587d9013a0b8c2688410804f0024022806b067a009a000c033000e000401a85f1008900d601a804580a601ac8a4403580d65434013d14900c100063048033000e1634012803b009601c4044806b0be21a6c15c80f50b6601f406187cd0fae003c3a587d90fd21ccc02780a100b60b8c1be8411209609dc0e48641062e009c0004033806601143798034806701140a48032808b01149898651056201fc05b81130b461baa022cbf526261944485845d0b422a34022400f801e0174026802f010e002431b80650a564e240248031011a01ec0908d2700d2012c02091930662077c7678de308520d62046c637001e01749c4852b009200c4032804d005e021c046888b01ce027c6d980690096010408580a8801f0ab431b866d11ae0174156863719f60304a36913301a6378a004c00f001100ee007803a8157003c1c140a9801e0552053c00f069d001e00780068143003ca3e409f801e085204ec00f1669026e0078b6e8117003c5904089801e2c12038c00f15f5019e0078bb880c3003c5ac4059801e2a7a029c00f1479013e0078a968097003c50e4041801e299200dc047002f003c0128a8901160224004874f003627cc00b8be522921d1439f87d30ea6013c00393130ca22e8468e816b02da00142a7849104f2152c03680912749006e007804100361af46384041801e0104638801b801e32b404c801b004a1d3c5f282b7257641ec002809f191d01060078be5003600943a78aef26fa00240f491490e7e1d2c5d08d7904de323a00dc00f004a0222006d2eb071e146c91c84f1008e0094112813b008200fc35c8309060e02dc050804b06e219b4100800d0d66036c1518ef3225e44a498780a9023e05dc705803d098a0164002897512ee2604240855f027a006a025c65d1a2e034c49982008083009401f8225008e01041f58d17040214f42ba40418436045201fd1170caa43fa006c02513360804020806b071e0c24183800d0546345c8a0912f22524c3c0b58e0b033e00f44c14033a1ea029c9898651008a01c426c8a8d08ba014a015c081269d00260198b9b00122ba40128b49150a00ac64480379bfe11e4039402b856a01ac9b3873f0e961a74453802b000d00ce0048ae9004a2d246588be1056e2a14035936703ea1cfa004c2ad02022e6c0128b4917c2010c6588009191226d40038591006e31ac01f80330e7e077c03590ba806f32242a78005194e157c01b40339bd2095415b8061090250043ab82fe802b0ab402a40098c12242c755804b17c20054019800900ce44cc0a3401593de1824025800502da00542ae8036802b00945a482b70c12012c00286b926262e6c31f80070d3616448a692a90eae2ba43ee8015090a31aa025c90b004a012c24b856f2626015c9508091252900de0128b4919622f8415b809b0c6a02644f7816d013a001c01b80ab19123aac158829b0c7e4aa40f58ae88157122405590e4813b00945a482b70ca201b448b890b1911026e5f08ca70a5a32c4623809d000e4c4c32893b7015a3aac15886a3005e4e4c635801504c6026a056c02516920adc2968c8926de245c0bc800913dd02760128b4917c20adc2968037013a32240b1848901571a64878409d806e14b4087802516922f8415b890b07ea2e6c34d91eb090212140308c6b002a026e00481770741012e04680990012012c2a980728013329c5f08281013632240048065013a2e6c09d813304c60c2478b409d8d6600945a4809d02d6068407e8432813b00945a48447108100260128b4900120014087855f211e1eec3ae91bc81370a045f080251692424c17291bd17361d5c3a18447217502662ac8022811b18dc004403d811a00f41d383911cc63f4c1389040807b00f404c839b1cba09c47e6408d811a026c1ca90391f9609c472c409ba0863f5c1388e68811b397c81e82711f9d0216189802900220ebc0a8808c8023026c0088531010900460088dc0813736bc1ca8dba81333f1c1388e56812b0fa44bb403da0760e6c81b4019807a0062048c03d04e9007601e801c810300f45784079807a21aa03ac03d015d01ce01e832680e300f487d406f807a44fa030c03d24cd015e01e8e4680a700f438e404b807a4932022c03d2645010e01e9342806300f435a402d801e) (ReplayFast.packedGroup 4 0x2600980012046000c00d90f5007e02dc08093810016148c02383590066089401282010546192400880310012017a008c101005e000c00280470066009435988550cda001c35b80d30052005c0bd813710f200441d18096802f020424d901b09dd004e000800b21ea0ac40ee400b80021aac01f800325d6006487a86a9027600748118005008e00cc012857517ea22e405b86b906e219b410086b3001644bc894802b078a00e40bb800f018e380443c92871dae49cc55e400f8402003c041811d1061003e18f821910d9002e070800925f2029455a83d280131acc047877921c64ce403740038002011c01980251bb6235c00180090016003c0099119002e154c8118bf5044a080401c80b708fa19ac07086b7011e040c2a240178026376c44f8017022a376c5fa40178026235c005800f1bb6223c5fa86b317d9004e00090f50066000446b800b001e004c91c802f0012000c6ed8047004a005c35c8bf50d56215433582e50146204c2ed80d3044a080409d85231a2e12442a58057266e01d40148f1b13ee27d4500810d13f1006e811830e802f005c46b800b001e1adc47c40178066235c005800f0a46004e0129049000e057a007c0250122032a005c55100450026004837500010026019802506e2002c004807923d9002e15683710002)) (q (ReplayFast.packedGroup 3 0x140bb800b225e4c3c8fc820900920e7401e895a8017011c87a91190066146c91c86b9001200bc0428171097219740184009805e009425b8735295200c432e801e800f001c00090f5001211dc23d81dc801300040038d190d55001e00090f50006408c005801300124c74003805f23f2475a003c0010006002c004804900e64e041318047004a080498e801306b200bc8118033044a43d42788177261e47e4007866b018e001c4ff9287073a025475c400980260004023800b204600cc1128003004a00242ad804304020d64151864901060484752811f1d21002600980010036040401f80b7001218dc00a80931281) (q (ReplayFast.packedGroup 1 0x146c017813b24721aac975803f001a006418485750d720024002855723e23bcc32e8170800b011c87a91190066146c91c86ab06121ae40048307005e) (ReplayFast.packedGroup 0 0x18001008e00cc87a80072232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32657 : (runProg 6 (evenMask 217) (s32657,get4 s32657 0) p32657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h112 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7612,(R u1 Z4 1)⟩,⟨(R Z912 u84 84),(R Z5064 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1931,Z5672,Z1931,Z1931⟩,⟨(R Z2689 u56 56),Z6909,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z247,(R Z4258 u93 93),(R Z7828 u116 116),Z247⟩,⟨Z1114,(R (R Z5176 u84 84) u112 112),Z1114,Z1114⟩,⟨Z2083,(R Z5798 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7060,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4555,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5333 u93 93) u112 112),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u12 Z2251 12),Z6718,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3451,(R Z7213 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z654,Z4928,Z654,Z654⟩,⟨Z1805,(R Z5475 u91 91),Z1805,Z1805⟩,⟨(R u64 Z2471 64),Z6812,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3670,(R Z7421 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3903 u84 84),Z7648,(R u65 Z33 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5090 u84 84) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1961,Z5694,Z1961,Z1961⟩,⟨(R Z2766 u125 125),Z6941,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z4307,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1183,(R Z5223 u93 93),Z1183,Z1183⟩,⟨Z2131,Z5833,Z2131,Z2131⟩,⟨(R u64 Z3077 64),Z7084,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4607,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1698 65),Z5371,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2289 u112 112),Z6740,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3509,Z7250,Z3509,Z3509⟩⟩,⟨⟨(R Z701 u94 94),(R Z4960 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1827,(R Z5504 u91 91),Z1827,Z1827⟩,⟨(R u121 Z2547 121),(R Z6837 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z7489,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R Z7716 u116 116),(R u65 Z66 65)⟩,⟨Z983,(R Z5128 u84 84),Z983,Z983⟩,⟨(R u7 Z1987 7),(R Z5734 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z6972,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R Z4383 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R Z5261 u112 112),Z1288,Z1288⟩,⟨Z2185,Z5990,Z2185,Z2185⟩,⟨Z3319,(R Z7126 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z549 12),(R Z4659 u112 112),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1743,(R Z5398 u112 112),Z1743,Z1743⟩,⟨Z2334,(R Z6762 u116 116),Z2334,Z2334⟩,⟨Z3564,(R Z7285 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),Z5007,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,(R Z5549 u93 93),Z1849,Z1849⟩,⟨(R Z2608 u116 116),Z6866,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,(R Z7520 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4170 u84 84),(R Z7764 u116 116),Z141⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5152 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u71 Z2023 71),(R Z5768 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2914 120),Z7018,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z386,Z4490,Z386,Z386⟩,⟨(R Z1364 u31 31),(R Z5292 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2224,Z6386,Z2224,Z2224⟩,⟨Z3376,(R Z7168 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z565 12),(R Z4909 u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1763,(R Z5446 u91 91),Z1763,Z1763⟩,⟨Z2403,Z6790,Z2403,Z2403⟩,⟨Z3620,Z7336,Z3620,Z3620⟩⟩,⟨⟨Z869,Z5034,Z869,Z869⟩,⟨Z1894,(R Z5575 u93 93),Z1894,Z1894⟩,⟨Z2658,Z6888,Z2658,Z2658⟩,⟨Z3791,Z7578,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7622,(R u1 Z14 1)⟩,⟨(R Z916 u84 84),(R Z5069 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5676,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2719,(R Z6915 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z268,Z4271,(R Z7846 u116 116),Z268⟩,⟨(R Z1123 u94 94),(R Z5188 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7068,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4563 u112 112),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5353,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u12 Z2255 12),Z6723,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4933,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1815,(R (R Z5481 u91 91) u112 112),Z1815,Z1815⟩,⟨(R Z2476 u46 46),(R Z6816 u116 116),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3675,Z7449,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,Z7673,(R u1 Z37 1)⟩,⟨Z971,(R (R (R Z5095 u84 84) u91 91) u112 112),Z971,Z971⟩,⟨Z1968,Z5703,Z1968,Z1968⟩,⟨(R Z2771 u125 125),Z6947,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4330 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5233 u93 93),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5843 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z7091,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z493,(R Z4622 u112 112),Z493,Z493⟩,⟨(R u65 Z1704 65),Z5377,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6746 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3527,Z7265,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4972 u93 93) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R Z5524 u93 93),Z1831,Z1831⟩,⟨Z2556,Z6844,Z2556,Z2556⟩,⟨Z3718,Z7496,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4126 u84 84),Z7741,(R u65 Z70 65)⟩,⟨Z987,(R Z5132 u84 84),Z987,Z987⟩,⟨(R u7 Z1995 7),Z5743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z6986,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4403 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5268,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3328,Z7145,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z553 12),Z4675,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1750,Z5406,Z1750,Z1750⟩,⟨(R Z2345 u125 125),Z6769,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3570,Z7299,Z3570,Z3570⟩⟩,⟨⟨Z833,(R Z5014 u112 112),Z833,Z833⟩,⟨Z1857,(R Z5557 u93 93),Z1857,Z1857⟩,⟨Z2613,(R Z6872 u116 116),Z2613,Z2613⟩,⟨Z3762,Z7540,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4199 u93 93),Z7804,(R u12 Z161 12)⟩,⟨Z1076,(R (R Z5158 u84 84) u112 112),Z1076,Z1076⟩,⟨(R Z2053 u56 56),Z5774,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7029 u116 116),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4499,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1397 12),Z5301,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2238 u123 123),Z6554,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z572 12),(R Z4913 u84 84),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1771,(R Z5452 u91 91),Z1771,Z1771⟩,⟨(R Z2425 u63 63),Z6795,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3639,(R Z7351 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z882,(R Z5040 u112 112),Z882,Z882⟩,⟨Z1902,Z5654,Z1902,Z1902⟩,⟨(R (R Z2664 u116 116) u123 123),Z6893,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3801,Z7589,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7628 u116 116),(R u65 Z21 65)⟩,⟨Z926,(R Z5077 u84 84),Z926,Z926⟩,⟨Z1952,Z5682,Z1952,Z1952⟩,⟨(R (R Z2743 u54 54) u61 61),Z6925,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4279,Z285,Z285⟩,⟨(R Z1128 u94 94),Z5200,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5817 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7074,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z473,Z4575,Z473,Z473⟩,⟨(R u1 Z1663 1),Z5357,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2259,(R Z6729 u116 116),Z2259,Z2259⟩,⟨Z3477,Z7224,Z3477,Z3477⟩⟩,⟨⟨Z680,Z4944,Z680,Z680⟩,⟨Z1819,(R (R Z5489 u91 91) u112 112),Z1819,Z1819⟩,⟨(R u57 Z2518 57),(R Z6827 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,(R Z7466 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,Z7690,(R u1 Z41 1)⟩,⟨Z975,(R (R Z5100 u84 84) u91 91),Z975,Z975⟩,⟨Z1973,Z5721,Z1973,Z1973⟩,⟨(R u126 Z2807 126),Z6955,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4339 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5250,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2163,Z5858,Z2163,Z2163⟩,⟨(R u126 Z3205 126),Z7100,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4635,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1726,(R Z5383 u112 112),Z1726,Z1726⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,⟨Z3533,(R Z7270 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z720 7),Z4993,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1835,(R Z5528 u93 93),Z1835,Z1835⟩,⟨(R (R Z2581 u54 54) u58 58),Z6858,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3733,Z7507,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),(R Z7746 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,(R Z5138 u84 84),Z992,Z992⟩,⟨(R u71 Z2010 71),Z5755,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6995,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4474,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z5272,Z1322,Z1322⟩,⟨Z2204,Z6194,Z2204,Z2204⟩,⟨Z3351,(R Z7150 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z557 12),Z4695,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1755,(R (R Z5419 u91 91) u93 93),Z1755,Z1755⟩,⟨(R u126 Z2382 126),Z6779,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,Z7308,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1866,(R Z5562 u93 93),Z1866,Z1866⟩,⟨Z2623,Z6878,Z2623,Z2623⟩,⟨Z3778,Z7548,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4214,(R Z7813 u116 116),(R Z190 u84 84)⟩,⟨Z1088,(R (R Z5165 u84 84) u112 112),Z1088,Z1088⟩,⟨Z2057,Z5784,Z2057,Z2057⟩,⟨(R u57 Z2940 57),Z7042,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4523,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1404 12),(R Z5315 u91 91),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨Z3425,Z7198,Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z4917 u84 84),Z632,Z632⟩,⟨Z1788,(R Z5464 u91 91),Z1788,Z1788⟩,⟨(R u127 Z2441 127),Z6801,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3647,Z7400,Z3647,Z3647⟩⟩,⟨⟨Z895,Z5049,Z895,Z895⟩,⟨(R Z1919 u69 69),Z5661,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2670,Z6897,Z2670,Z2670⟩,⟨Z3808,Z7593,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7639,(R u65 Z26 65)⟩,⟨Z940,(R Z5083 u84 84),Z940,Z940⟩,⟨Z1956,(R Z5688 u112 112),Z1956,Z1956⟩,⟨Z2757,Z6932,Z2757,Z2757⟩⟩,⟨⟨Z291,Z4294,Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5210 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,Z4591,Z485,Z485⟩,⟨(R u65 Z1689 65),Z5363,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2270,Z6734,Z2270,Z2270⟩,⟨Z3500,Z7241,Z3500,Z3500⟩⟩,⟨⟨Z691,Z4948,Z691,Z691⟩,⟨Z1823,(R Z5495 u91 91),Z1823,Z1823⟩,⟨(R u121 Z2538 121),Z6833,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3696,Z7479,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,Z7707,(R u65 Z62 65)⟩,⟨Z979,(R (R Z5109 u84 84) u93 93),Z979,Z979⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6960,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4362 u91 91),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5256,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7105 u116 116),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4651 u112 112),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1736,Z5391,Z1736,Z1736⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z7277,Z3547,Z3547⟩⟩,⟨⟨(R Z782 u32 32),Z4997,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1844,(R Z5540 u93 93),Z1844,Z1844⟩,⟨(R (R Z2586 u54 54) u58 58),Z6862,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3739,Z7512,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4162 u84 84) u112 112),Z7753,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5148 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5762,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2865 127),Z7011,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4483,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1339 u94 94),(R Z5285 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2216,Z6334,Z2216,Z2216⟩,⟨Z3359,Z7158,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z561 12),Z4715,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1759,(R (R Z5429 u91 91) u93 93),Z1759,Z1759⟩,⟨(R u126 Z2394 126),Z6785,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z7327,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),Z5025,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),(R (R Z5568 u93 93) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2637,Z6884,Z2637,Z2637⟩,⟨Z3784,Z7561,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4239,Z7822,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2069,Z5792,Z2069,Z2069⟩,⟨(R u57 Z2947 57),Z7049,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4535,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u12 Z1414 12),(R Z5323 u91 91),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2246 12),Z6714,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3439,Z7204,Z3439,Z3439⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4923 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1793,(R Z5469 u91 91),Z1793,Z1793⟩,⟨Z2461,Z6807,Z2461,Z2461⟩,⟨Z3658,Z7412,Z3658,Z3658⟩⟩,⟨⟨Z908,(R (R Z5059 u84 84) u93 93),Z908,Z908⟩,⟨(R Z1923 u69 69),Z5666,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2680,Z6903,Z2680,Z2680⟩,⟨Z3823,Z7607,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,Z7614,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z5065 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5673 u112 112),Z1937,Z1937⟩,⟨Z2690,Z6911,Z2690,Z2690⟩⟩,⟨⟨Z263,(R Z4259 u93 93),(R Z7830 u116 116),Z263⟩,⟨Z1115,(R Z5178 u84 84),Z1115,Z1115⟩,⟨(R u57 Z2086 57),(R Z5800 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z7061,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z447,Z4558,Z447,Z447⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5336 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u12 Z2252 12),Z6719,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3452,Z7215,Z3452,Z3452⟩⟩,⟨⟨Z657,(R Z4930 u112 112),Z657,Z657⟩,⟨Z1808,(R Z5476 u91 91),Z1808,Z1808⟩,⟨Z2472,Z6813,Z2472,Z2472⟩,⟨Z3671,Z7428,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,Z7661,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5091 u84 84) u91 91),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1963,Z5696,Z1963,Z1963⟩,⟨(R Z2767 u125 125),Z6942,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4314 u91 91) u93 93),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1203 u32 32),(R Z5224 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,(R Z5838 u112 112),Z2136,Z2136⟩,⟨(R u64 Z3088 64),Z7085,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4613,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1700 65),Z5374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6741,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3512,Z7252,Z3512,Z3512⟩⟩,⟨⟨(R Z702 u94 94),(R Z4961 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1828,(R Z5521 u93 93),Z1828,Z1828⟩,⟨(R u121 Z2548 121),Z6840,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z7490,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R Z7725 u116 116),(R u65 Z67 65)⟩,⟨Z984,(R Z5129 u84 84),Z984,Z984⟩,⟨(R u7 Z1990 7),(R Z5736 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),Z6976,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4386 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5262,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨Z3321,Z7130,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z550 12),(R Z4666 u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1744,(R Z5399 u112 112),Z1744,Z1744⟩,⟨Z2336,Z6764,Z2336,Z2336⟩,⟨Z3566,(R Z7288 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),Z5008,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,(R Z5551 u93 93),Z1851,Z1851⟩,⟨(R Z2610 u116 116),(R Z6867 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3757,Z7527,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4174 u84 84),Z7798,(R u12 Z155 12)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5153 u84 84),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2030,(R Z5769 u112 112),Z2030,Z2030⟩,⟨(R u120 Z2920 120),(R Z7020 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨Z1365,(R Z5293 u112 112),Z1365,Z1365⟩,⟨Z2226,(R Z6394 u116 116),Z2226,Z2226⟩,⟨Z3380,(R Z7170 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z566 12),(R Z4910 u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1764,(R (R Z5447 u91 91) u112 112),Z1764,Z1764⟩,⟨Z2405,(R Z6791 u116 116),Z2405,Z2405⟩,⟨Z3632,Z7337,Z3632,Z3632⟩⟩,⟨⟨Z875,(R Z5036 u112 112),Z875,Z875⟩,⟨Z1895,(R Z5579 u93 93),Z1895,Z1895⟩,⟨(R (R Z2660 u116 116) u123 123),Z6889,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3792,Z7583,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,Z7623,(R u1 Z17 1)⟩,⟨Z921,(R Z5071 u84 84),Z921,Z921⟩,⟨(R (R Z1949 u46 46) u54 54),Z5678,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2735,Z6918,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4274,(R Z7849 u116 116),Z269⟩,⟨(R Z1124 u94 94),Z5196,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z5807,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7069,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4566,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5354,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2256,Z6725,Z2256,Z2256⟩,⟨Z3458,Z7221,Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4935,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1816,(R Z5482 u91 91),Z1816,Z1816⟩,⟨Z2507,Z6818,Z2507,Z2507⟩,⟨Z3677,Z7461,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4059,Z7675,(R u1 Z38 1)⟩,⟨Z972,(R (R Z5096 u84 84) u91 91),Z972,Z972⟩,⟨Z1969,(R Z5710 u112 112),Z1969,Z1969⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6952,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4331 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1222 96),Z5247,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5845 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7093 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4623 u112 112),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1712,Z5378,Z1712,Z1712⟩,⟨(R (R Z2294 u76 76) u112 112),Z6748,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3528,Z7266,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1832,(R (R Z5525 u93 93) u112 112),Z1832,Z1832⟩,⟨Z2560,(R Z6846 u116 116),Z2560,Z2560⟩,⟨Z3719,Z7497,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4127 u84 84),Z7742,(R u65 Z71 65)⟩,⟨Z988,(R Z5133 u84 84),Z988,Z988⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2852 120),Z6988,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4407 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5269,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z554 12),Z4679,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1752,Z5408,Z1752,Z1752⟩,⟨(R Z2346 u125 125),Z6771,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3572,Z7300,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,(R (R Z5559 u93 93) u112 112),Z1859,Z1859⟩,⟨Z2616,Z6874,Z2616,Z2616⟩,⟨Z3763,Z7541,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,Z4206,(R Z7806 u116 116),Z164⟩,⟨Z1077,(R Z5159 u84 84),Z1077,Z1077⟩,⟨(R Z2054 u56 56),Z5777,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7032 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4505,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z5303,Z1398,Z1398⟩,⟨(R Z2239 u123 123),Z6602,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3386,Z7192,Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R Z4914 u84 84) u112 112),Z599,Z599⟩,⟨Z1773,(R (R Z5457 u91 91) u112 112),Z1773,Z1773⟩,⟨(R Z2426 u63 63),Z6796,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3642,(R Z7375 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z885,Z5042,Z885,Z885⟩,⟨Z1905,Z5655,Z1905,Z1905⟩,⟨(R Z2665 u123 123),Z6894,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3803,Z7590,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7629,(R u65 Z22 65)⟩,⟨Z932,(R Z5078 u84 84),Z932,Z932⟩,⟨Z1953,Z5683,Z1953,Z1953⟩,⟨(R (R Z2744 u54 54) u61 61),Z6926,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4283,Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5201 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5818 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z476,Z4582,Z476,Z476⟩,⟨(R u1 Z1666 1),Z5358,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u12 Z2260 12),Z6731,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3489,(R Z7225 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z682,(R Z4945 u112 112),Z682,Z682⟩,⟨Z1820,(R (R Z5490 u91 91) u112 112),Z1820,Z1820⟩,⟨(R u57 Z2521 57),Z6829,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3691,Z7469,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4083,Z7693,(R u1 Z42 1)⟩,⟨Z976,(R (R Z5103 u84 84) u93 93),Z976,Z976⟩,⟨Z1974,Z5723,Z1974,Z1974⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6957 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4342 u91 91) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5251 u112 112),Z1235,Z1235⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z7101,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4642,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1729,Z5386,Z1729,Z1729⟩,⟨(R (R Z2316 u46 46) u61 61),Z6753,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z7273,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),Z4994,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,(R Z5530 u93 93),Z1836,Z1836⟩,⟨(R (R Z2582 u54 54) u58 58),Z6859,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3735,Z7508,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4143 u84 84),Z7749,(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,(R (R Z5141 u84 84) u112 112),Z994,Z994⟩,⟨(R u71 Z2012 71),Z5757,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2857 120),Z6996,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4475,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1328,Z5275,Z1328,Z1328⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z558 12),Z4702,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1756,(R (R Z5423 u91 91) u93 93),Z1756,Z1756⟩,⟨(R u126 Z2384 126),Z6780,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),Z5021,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),(R Z5564 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2632,(R Z6879 u116 116),Z2632,Z2632⟩,⟨Z3780,(R Z7550 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4226 u112 112),(R Z7815 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5166 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 Z2059 120),(R Z5789 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2941 57),Z7043,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4526 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u12 Z1408 12),(R Z5319 u91 91),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2243,(R Z6646 u116 116),Z2243,Z2243⟩,⟨Z3427,(R Z7200 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4919 u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1789,(R Z5465 u91 91),Z1789,Z1789⟩,⟨(R u127 Z2444 127),Z6802,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3649,Z7405,Z3649,Z3649⟩⟩,⟨⟨Z897,Z5052,Z897,Z897⟩,⟨(R Z1920 u69 69),Z5663,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,⟨Z3809,Z7594,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7641 u116 116),(R u65 Z27 65)⟩,⟨Z941,(R Z5084 u84 84),Z941,Z941⟩,⟨Z1957,(R Z5689 u112 112),Z1957,Z1957⟩,⟨Z2758,Z6934,Z2758,Z2758⟩⟩,⟨⟨Z293,Z4298,Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z5214 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5826,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z7080 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,(R Z4594 u112 112),Z486,Z486⟩,⟨(R u65 Z1692 65),Z5365,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2271,Z6735,Z2271,Z2271⟩,⟨Z3501,Z7244,Z3501,Z3501⟩⟩,⟨⟨Z693,Z4950,Z693,Z693⟩,⟨Z1824,(R Z5497 u91 91),Z1824,Z1824⟩,⟨(R u121 Z2541 121),Z6834,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7481 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4094 u112 112),(R Z7710 u116 116),(R u65 Z63 65)⟩,⟨Z980,(R (R Z5111 u84 84) u93 93),Z980,Z980⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6961,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4363 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z5970,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7107,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4654 u112 112),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1738,Z5393,Z1738,Z1738⟩,⟨Z2323,Z6759,Z2323,Z2323⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩,⟨⟨(R u96 Z798 96),Z4998,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1845,(R Z5542 u93 93),Z1845,Z1845⟩,⟨Z2596,Z6863,Z2596,Z2596⟩,⟨Z3741,Z7516,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4163 u84 84) u112 112),Z7754,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5149 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2868 127),Z7012,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4485 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1340 u94 94),Z5286,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2217,(R Z6342 u116 116),Z2217,Z2217⟩,⟨Z3372,Z7160,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z562 12),(R Z4904 u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1760,(R Z5443 u91 91),Z1760,Z1760⟩,⟨(R Z2396 u112 112),Z6786,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3595,Z7328,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5570 u93 93) u112 112),Z1871,Z1871⟩,⟨Z2639,Z6885,Z2639,Z2639⟩,⟨Z3786,(R Z7562 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4246,Z7823,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5172 u84 84) u112 112),Z1103,Z1103⟩,⟨(R u120 Z2072 120),Z5794,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7050,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,Z4539,Z436,Z436⟩,⟨(R u96 Z1433 96),(R Z5325 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2248,Z6715,Z2248,Z2248⟩,⟨Z3441,Z7205,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z4925,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1796,(R Z5471 u91 91),Z1796,Z1796⟩,⟨(R u64 Z2462 64),Z6808,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3661,Z7413,Z3661,Z3661⟩⟩,⟨⟨Z909,(R Z5061 u84 84),Z909,Z909⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2681,Z6904,Z2681,Z2681⟩,⟨Z3824,Z7608,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7616 u116 116),(R u1 Z7 1)⟩,⟨(R Z914 u84 84),(R (R Z5066 u84 84) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5674,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2691 u56 56),Z6912,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z266,Z4266,(R Z7842 u116 116),Z266⟩,⟨Z1118,(R Z5181 u84 84),Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z5802,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z7063,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4559,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5338 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2253,Z6720,Z2253,Z2253⟩,⟨Z3454,Z7216,Z3454,Z3454⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨Z1813,(R Z5477 u91 91),Z1813,Z1813⟩,⟨(R u64 Z2473 64),Z6814,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3672,(R Z7442 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,(R Z3915 u91 91),(R Z7665 u116 116),Z35⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z5092 u84 84) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1965,Z5698,Z1965,Z1965⟩,⟨(R Z2769 u125 125),(R Z6944 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4315 u91 91) u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1205 u56 56),(R Z5225 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2138,(R Z5839 u112 112),Z2138,Z2138⟩,⟨(R u64 Z3089 64),Z7087,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z491,Z4614,Z491,Z491⟩,⟨(R u65 Z1701 65),(R Z5375 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6743,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3519,Z7253,Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),(R Z4964 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1829,(R Z5522 u93 93),Z1829,Z1829⟩,⟨(R u121 Z2550 121),Z6841,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3715,Z7491,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R Z7728 u116 116),(R u65 Z68 65)⟩,⟨Z985,(R Z5130 u84 84),Z985,Z985⟩,⟨(R u7 Z1992 7),Z5738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6978,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4391 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5263,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,Z6014,Z2187,Z2187⟩,⟨Z3323,Z7132,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z551 12),(R Z4667 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1746,(R Z5401 u112 112),Z1746,Z1746⟩,⟨(R Z2342 u125 125),Z6766,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3568,(R Z7290 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R (R Z5552 u93 93) u112 112),Z1853,Z1853⟩,⟨Z2611,Z6869,Z2611,Z2611⟩,⟨Z3759,(R Z7529 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4182 u84 84),Z7799,(R u12 Z156 12)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5155 u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2041,(R Z5770 u112 112),Z2041,Z2041⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7025 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4495,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5294 u112 112),Z1394,Z1394⟩,⟨Z2233,Z6410,Z2233,Z2233⟩,⟨Z3382,(R Z7186 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z569 12),(R Z4911 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1765,(R Z5448 u91 91),Z1765,Z1765⟩,⟨Z2408,Z6793,Z2408,Z2408⟩,⟨Z3633,Z7338,Z3633,Z3633⟩⟩,⟨⟨Z877,(R Z5037 u112 112),Z877,Z877⟩,⟨Z1897,(R Z5582 u93 93),Z1897,Z1897⟩,⟨(R (R Z2661 u116 116) u123 123),Z6890,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3799,Z7584,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7624,(R u1 Z18 1)⟩,⟨Z922,(R (R Z5073 u84 84) u91 91),Z922,Z922⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5680 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6920,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4275,Z270,Z270⟩,⟨(R Z1126 u94 94),Z5197,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),Z5809,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7071,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,Z4570,Z459,Z459⟩,⟨(R u96 Z1649 96),Z5355,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u12 Z2257 12),Z6726,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3469,Z7222,Z3469,Z3469⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4940,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1817,(R Z5486 u91 91),Z1817,Z1817⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3679,Z7463,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4063 u91 91),(R Z7676 u116 116),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5097 u84 84) u91 91),Z973,Z973⟩,⟨Z1971,Z5715,Z1971,Z1971⟩,⟨(R u126 Z2803 126),Z6953,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5248,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5848 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3120 u123 123) u128 128),Z7096,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z497 12),Z4627,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1723,Z5380,Z1723,Z1723⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3530,Z7267,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),Z4991,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R Z5526 u93 93),Z1833,Z1833⟩,⟨Z2563,Z6856,Z2563,Z2563⟩,⟨Z3722,(R Z7499 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4130 u84 84) u91 91),Z7743,Z87⟩,⟨Z989,(R Z5134 u84 84),Z989,Z989⟩,⟨(R u7 Z1997 7),Z5748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6990 u116 116),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4414 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1316,(R Z5270 u112 112),Z1316,Z1316⟩,⟨Z2196,Z6138,Z2196,Z2196⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z555 12),Z4686,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1753,Z5410,Z1753,Z1753⟩,⟨(R Z2347 u125 125),Z6772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3574,Z7302,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),Z5016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,(R Z5560 u93 93),Z1862,Z1862⟩,⟨Z2619,Z6875,Z2619,Z2619⟩,⟨Z3775,(R Z7544 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4210,Z7808,(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5160 u84 84),Z1079,Z1079⟩,⟨(R Z2055 u56 56),Z5779,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7038,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1402 12),Z5305,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2240 u123 123),Z6614,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3388,Z7195,Z3388,Z3388⟩⟩,⟨⟨Z609,(R Z4915 u84 84),Z609,Z609⟩,⟨Z1779,(R Z5458 u91 91),Z1779,Z1779⟩,⟨(R Z2427 u63 63),Z6799,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3644,Z7398,Z3644,Z3644⟩⟩,⟨⟨Z887,Z5043,Z887,Z887⟩,⟨Z1908,(R Z5656 u112 112),Z1908,Z1908⟩,⟨Z2668,Z6895,Z2668,Z2668⟩,⟨Z3805,Z7591,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R Z7630 u116 116),(R u65 Z23 65)⟩,⟨Z935,(R Z5080 u84 84),Z935,Z935⟩,⟨Z1954,Z5685,Z1954,Z1954⟩,⟨(R Z2745 u61 61),Z6927,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z288,(R Z4286 u112 112),Z288,Z288⟩,⟨(R u7 Z1135 7),Z5204,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5819 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7076,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z483,Z4583,Z483,Z483⟩,⟨(R u1 Z1669 1),Z5359,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u12 Z2261 12),Z6732,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3491,Z7227,Z3491,Z3491⟩⟩,⟨⟨Z683,Z4946,Z683,Z683⟩,⟨Z1821,(R (R Z5492 u91 91) u112 112),Z1821,Z1821⟩,⟨(R u57 Z2522 57),Z6831,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3692,Z7470,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R Z7695 u116 116),(R u1 Z44 1)⟩,⟨Z977,(R (R Z5107 u84 84) u93 93),Z977,Z977⟩,⟨Z1975,(R Z5725 u112 112),Z1975,Z1975⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6958,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4343 u91 91) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z5252,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,Z5954,Z2167,Z2167⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7103,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,Z4643,Z519,Z519⟩,⟨Z1734,Z5388,Z1734,Z1734⟩,⟨(R (R Z2318 u46 46) u61 61),Z6754,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7274,Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z4995 u112 112),Z758,Z758⟩,⟨Z1837,(R (R Z5535 u93 93) u112 112),Z1837,Z1837⟩,⟨(R Z2584 u58 58),Z6860,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3737,Z7509,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4150 u84 84),Z7750,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5142 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z5759,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6997,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4478,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1336 u94 94),(R Z5278 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨Z3353,Z7154,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z559 12),Z4703,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1757,(R (R (R Z5424 u91 91) u93 93) u112 112),Z1757,Z1757⟩,⟨(R u126 Z2391 126),Z6782,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z7322,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z5022 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),(R (R Z5566 u93 93) u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2634,(R Z6881 u116 116),Z2634,Z2634⟩,⟨Z3782,Z7557,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4227 u112 112),Z7819,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5167 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u120 Z2062 120),Z5790,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2945 57),Z7046,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,(R (R Z5320 u91 91) u112 112),Z1409,Z1409⟩,⟨Z2244,(R Z6694 u116 116),Z2244,Z2244⟩,⟨Z3433,Z7202,Z3433,Z3433⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4921,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1790,(R (R Z5466 u91 91) u112 112),Z1790,Z1790⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6804 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3651,Z7407,Z3651,Z3651⟩⟩,⟨⟨Z899,(R Z5057 u84 84),Z899,Z899⟩,⟨(R Z1921 u69 69),Z5664,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2675,(R Z6899 u116 116),Z2675,Z2675⟩,⟨Z3818,(R Z7595 u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,Z7644,(R u65 Z31 65)⟩,⟨Z942,(R Z5086 u84 84),Z942,Z942⟩,⟨Z1959,(R Z5691 u112 112),Z1959,Z1959⟩,⟨Z2761,Z6938,Z2761,Z2761⟩⟩,⟨⟨(R Z294 u69 69),Z4299,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),(R (R Z5215 u91 91) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7082,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4595 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5366 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2276,Z6737,Z2276,Z2276⟩,⟨Z3505,(R Z7246 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z696,(R Z4954 u91 91),Z696,Z696⟩,⟨Z1825,(R Z5499 u91 91),Z1825,Z1825⟩,⟨(R u121 Z2542 121),Z6835,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,(R Z7484 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4095 u112 112),Z7713,(R u65 Z64 65)⟩,⟨Z981,(R (R Z5113 u84 84) u93 93),Z981,Z981⟩,⟨(R u7 Z1984 7),(R Z5732 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6965,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4374 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z5259,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z547 12),(R Z4655 u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1740,Z5395,Z1740,Z1740⟩,⟨Z2325,Z6760,Z2325,Z2325⟩,⟨Z3551,(R Z7281 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5000,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1846,(R (R Z5544 u93 93) u112 112),Z1846,Z1846⟩,⟨Z2605,Z6864,Z2605,Z2605⟩,⟨Z3750,Z7517,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4166 u84 84),Z7759,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z5150 u84 84) u112 112),Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z5764,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2907 120),(R Z7014 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4486 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1349,Z5287,Z1349,Z1349⟩,⟨Z2220,Z6354,Z2220,Z2220⟩,⟨Z3373,Z7163,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z563 12),(R Z4905 u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1761,(R Z5444 u91 91),Z1761,Z1761⟩,⟨Z2401,Z6788,Z2401,Z2401⟩,⟨Z3596,Z7332,Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z5029 u112 112),Z859,Z859⟩,⟨Z1879,(R Z5572 u93 93),Z1879,Z1879⟩,⟨Z2651,Z6886,Z2651,Z2651⟩,⟨Z3787,Z7568,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4254 u91 91),(R Z7825 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z5173 u84 84) u112 112),Z1108,Z1108⟩,⟨(R u120 Z2075 120),(R Z5796 u112 112),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2951 121),(R Z7051 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4546,Z440,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5328 u93 93),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2249 12),Z6716,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3445,Z7209,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4926,Z652,Z652⟩,⟨Z1797,(R Z5473 u91 91),Z1797,Z1797⟩,⟨Z2463,Z6810,Z2463,Z2463⟩,⟨Z3663,Z7417,Z3663,Z3663⟩⟩,⟨⟨Z910,(R Z5062 u84 84),Z910,Z910⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨Z2682,Z6905,Z2682,Z2682⟩,⟨Z3825,Z7609,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R Z7621 u116 116),(R u1 Z13 1)⟩,⟨Z915,(R Z5067 u84 84),Z915,Z915⟩,⟨(R Z1946 u46 46),Z5675,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2692 u56 56),Z6913,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z267,Z4267,(R Z7844 u116 116),Z267⟩,⟨Z1121,(R Z5185 u84 84),Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z5803,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),Z7064,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4562 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5352,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2254,Z6721,Z2254,Z2254⟩,⟨Z3455,Z7217,Z3455,Z3455⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4932,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1814,(R Z5479 u91 91),Z1814,Z1814⟩,⟨(R u64 Z2474 64),Z6815,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3674,Z7448,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R Z7671 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5094 u84 84) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1966,Z5700,Z1966,Z1966⟩,⟨(R Z2770 u125 125),Z6946,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4322 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5228 u93 93) u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2151,(R Z5841 u112 112),Z2151,Z2151⟩,⟨(R Z3095 u58 58),Z7089,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z492 u76 76),Z4615,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1703 65),Z5376,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2292 u76 76),Z6744,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3524,(R Z7255 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z704 u94 94),(R Z4967 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1830,(R Z5523 u93 93),Z1830,Z1830⟩,⟨(R u121 Z2551 121),Z6843,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),(R Z7730 u116 116),(R u65 Z69 65)⟩,⟨Z986,(R (R Z5131 u84 84) u112 112),Z986,Z986⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6980 u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4399 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u58 58),Z5266,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2188,(R Z6022 u116 116),Z2188,Z2188⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z552 12),Z4674,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1749,Z5404,Z1749,Z1749⟩,⟨(R Z2344 u125 125),Z6767,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3569,Z7293,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z830 1),Z5013,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1855,(R Z5553 u93 93),Z1855,Z1855⟩,⟨(R Z2612 u116 116),Z6870,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3760,Z7539,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4191,(R Z7801 u116 116),(R u12 Z159 12)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5157 u84 84),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2052,(R Z5772 u112 112),Z2052,Z2052⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7026,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4498,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1396,(R Z5296 u112 112),Z1396,Z1396⟩,⟨(R Z2236 u123 123),Z6478,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z570 12),(R Z4912 u84 84),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1768,(R Z5450 u91 91),Z1768,Z1768⟩,⟨Z2423,Z6794,Z2423,Z2423⟩,⟨Z3635,Z7347,Z3635,Z3635⟩⟩,⟨⟨Z879,(R Z5038 u112 112),Z879,Z879⟩,⟨Z1900,Z5653,Z1900,Z1900⟩,⟨(R (R Z2663 u116 116) u123 123),Z6891,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3800,(R Z7586 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7625 u116 116),(R u65 Z19 65)⟩,⟨Z924,(R Z5076 u84 84),Z924,Z924⟩,⟨Z1951,Z5681,Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),Z6924,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z284,Z4278,Z284,Z284⟩,⟨(R Z1127 u94 94),Z5198,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),Z5812,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7072,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z472,Z4571,Z472,Z472⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5356 u112 112),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u12 Z2258 12),Z6727,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3472,Z7223,Z3472,Z3472⟩⟩,⟨⟨Z679,Z4942,Z679,Z679⟩,⟨Z1818,(R (R Z5488 u91 91) u112 112),Z1818,Z1818⟩,⟨(R u57 Z2512 57),Z6825,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,Z7464,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4067 u93 93),(R Z7680 u116 116),(R u1 Z40 1)⟩,⟨Z974,(R (R Z5098 u84 84) u91 91),Z974,Z974⟩,⟨Z1972,(R Z5718 u112 112),Z1972,Z1972⟩,⟨(R u126 Z2806 126),Z6954,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4335 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),Z5249,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5855,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7097,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4631,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1724,Z5382,Z1724,Z1724⟩,⟨Z2308,Z6750,Z2308,Z2308⟩,⟨Z3531,Z7268,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),Z4992,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R Z5527 u93 93),Z1834,Z1834⟩,⟨Z2576,Z6857,Z2576,Z2576⟩,⟨Z3724,Z7506,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4135 u84 84) u93 93),Z7744,Z88⟩,⟨Z990,(R Z5136 u84 84),Z990,Z990⟩,⟨(R u71 Z2007 71),(R Z5754 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2854 120),Z6993,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4415 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1317,Z5271,Z1317,Z1317⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨Z3341,Z7148,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z556 12),Z4687,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨(R u126 Z2380 126),Z6775,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3578,Z7303,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z845 65),Z5017,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u116 116),(R Z5561 u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2620,(R Z6876 u116 116),Z2620,Z2620⟩,⟨Z3776,Z7547,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4211,(R Z7810 u116 116),(R Z189 u76 76)⟩,⟨Z1082,(R Z5163 u84 84),Z1082,Z1082⟩,⟨(R Z2056 u56 56),Z5781,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2939 57),Z7040,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4507,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1403,Z5308,Z1403,Z1403⟩,⟨(R Z2241 u123 123),(R Z6622 u116 116),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3390,Z7197,Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z4916 u84 84),Z621,Z621⟩,⟨Z1787,(R Z5462 u91 91),Z1787,Z1787⟩,⟨(R u127 Z2439 127),Z6800,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3645,Z7399,Z3645,Z3645⟩⟩,⟨⟨Z888,Z5045,Z888,Z888⟩,⟨Z1914,Z5657,Z1914,Z1914⟩,⟨Z2669,Z6896,Z2669,Z2669⟩,⟨Z3806,Z7592,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z7637,(R u65 Z25 65)⟩,⟨Z938,(R (R Z5081 u84 84) u112 112),Z938,Z938⟩,⟨Z1955,(R Z5687 u112 112),Z1955,Z1955⟩,⟨Z2748,Z6928,Z2748,Z2748⟩⟩,⟨⟨Z289,Z4291,Z289,Z289⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z5821 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z7077,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,Z4590,Z484,Z484⟩,⟨(R u1 Z1672 1),Z5361,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u12 Z2262 12),Z6733,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3498,Z7228,Z3498,Z3498⟩⟩,⟨⟨Z689,Z4947,Z689,Z689⟩,⟨Z1822,(R Z5494 u91 91),Z1822,Z1822⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3694,(R Z7472 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,Z7705,(R u1 Z45 1)⟩,⟨Z978,(R (R (R Z5108 u84 84) u93 93) u112 112),Z978,Z978⟩,⟨Z1976,Z5726,Z1976,Z1976⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6959,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R Z4350 u91 91),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u57 Z1242 57),Z5254,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,Z5958,Z2173,Z2173⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7104,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4650 u112 112),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1735,(R Z5390 u112 112),Z1735,Z1735⟩,⟨(R (R Z2319 u46 46) u61 61),Z6756,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,(R Z7276 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z771 12),Z4996,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1838,(R Z5538 u93 93),Z1838,Z1838⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6861 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R Z7510 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4154 u84 84),(R Z7752 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R Z5146 u84 84),Z1030,Z1030⟩,⟨(R u71 Z2016 71),(R Z5761 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2862 127),Z7009,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4482,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1337 u94 94),Z5283,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2214,Z6310,Z2214,Z2214⟩,⟨Z3357,(R Z7156 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z560 12),Z4714,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1758,(R (R Z5425 u91 91) u93 93),Z1758,Z1758⟩,⟨(R u126 Z2393 126),Z6783,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,Z7326,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),Z5023,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u116 116),(R (R Z5567 u93 93) u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2635,(R Z6883 u116 116),Z2635,Z2635⟩,⟨Z3783,(R Z7559 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4231,(R Z7821 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5168 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2068 120),Z5791,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4534,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u12 Z1410 12),(R Z5321 u91 91),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2245,Z6713,Z2245,Z2245⟩,⟨Z3437,Z7203,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z4922 u91 91),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1791,(R Z5468 u91 91),Z1791,Z1791⟩,⟨Z2459,Z6806,Z2459,Z2459⟩,⟨Z3653,(R Z7409 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z907,(R (R Z5058 u84 84) u91 91),Z907,Z907⟩,⟨(R Z1922 u69 69),(R Z5665 u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2676,Z6900,Z2676,Z2676⟩,⟨Z3821,Z7596,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,Z7646,(R u65 Z32 65)⟩,⟨Z943,(R (R (R Z5088 u84 84) u91 91) u93 93),Z943,Z943⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨Z2764,Z6939,Z2764,Z2764⟩⟩,⟨⟨(R Z295 u69 69),Z4306,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1182,(R Z5220 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7083,Z3071,Z3071⟩⟩,⟨⟨(R Z488 u76 76),Z4602,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),Z5369,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2282,Z6738,Z2282,Z2282⟩,⟨Z3506,Z7249,Z3506,Z3506⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4959 u91 91) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1826,(R Z5501 u91 91),Z1826,Z1826⟩,⟨(R u121 Z2544 121),Z6836,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3710,(R Z7486 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,Z7714,(R u65 Z65 65)⟩,⟨Z982,(R Z5127 u84 84),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5733 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z6969 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4382 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5260,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2183,Z5986,Z2183,Z2183⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z548 12),(R Z4658 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1741,(R Z5397 u112 112),Z1741,Z1741⟩,⟨Z2332,Z6761,Z2332,Z2332⟩,⟨Z3563,Z7283,Z3563,Z3563⟩⟩,⟨⟨Z811,(R Z5005 u112 112),Z811,Z811⟩,⟨Z1848,(R Z5547 u93 93),Z1848,Z1848⟩,⟨(R Z2607 u116 116),Z6865,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3754,Z7518,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u84 84),(R Z7761 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5151 u84 84),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u71 Z2022 71),Z5766,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2908 120),Z7017,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4487 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u31 31),Z5290,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2222,Z6362,Z2222,Z2222⟩,⟨Z3375,(R Z7165 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4906 u84 84) u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1762,(R Z5445 u91 91),Z1762,Z1762⟩,⟨Z2402,Z6789,Z2402,Z2402⟩,⟨Z3613,Z7335,Z3613,Z3613⟩⟩,⟨⟨Z864,Z5030,Z864,Z864⟩,⟨Z1893,(R Z5573 u93 93),Z1893,Z1893⟩,⟨Z2652,Z6887,Z2652,Z2652⟩,⟨Z3789,Z7572,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4255 u91 91),Z7827,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R Z5174 u84 84) u112 112),Z1112,Z1112⟩,⟨(R Z2078 u112 112),(R Z5797 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2952 121),Z7054,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z443 12),Z4554,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5332 u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2250,Z6717,Z2250,Z2250⟩,⟨Z3446,Z7211,Z3446,Z3446⟩⟩,⟨⟨Z653,Z4927,Z653,Z653⟩,⟨Z1799,(R (R Z5474 u91 91) u112 112),Z1799,Z1799⟩,⟨(R u64 Z2464 64),Z6811,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3665,Z7418,Z3665,Z3665⟩⟩,⟨⟨(R Z911 u84 84),(R Z5063 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1928,Z5670,Z1928,Z1928⟩,⟨Z2686,Z6906,Z2686,Z2686⟩,⟨Z3830,(R Z7610 u116 116),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32657 ok32657)
