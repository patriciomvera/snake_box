import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s19628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15704391786) (lf 57349) (lf 57349)) (node (lf 1351106279510458404) (lf 1130491476795719692) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 119311307530437) (lf 3211543)) (node (node (lf 112711552966797) (lf 117655261069352) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104703966975552176150) (lf 5682263784414951669772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832853205) (lf 3342673)) (node (node (lf 10256777031044682629126) (lf 9150548930943806783542) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 6789149501329412243482) (lf 13624729795) (lf 13624729795)) (lf 1892553) (lf 1116998270033264704)) (node (node (lf 1008894837821505680) (lf 1008916275210747976) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8043708269824413548682) (lf 8121147447) (lf 109963645616186))) (node (node (node (lf 1335443) (lf 8264961085922410414108) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1130494776001740822) (lf 7449468967) (lf 7449468967)) (lf 118211661586583) (lf 3195173)) (node (node (lf 1695883) (lf 7822284272944942678060) (lf 1695883) (lf 1695883)) (node (lf 66524279136297) (lf 7305604284502109274124) (lf 66524279136297) (lf 66524279136297)) (lf 105785658228184424395685918) (lf 3277151)) (node (node (lf 120407060603027) (lf 918836586081779770) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295834821) (lf 6789194543922755797030) (lf 14295834821) (lf 14295834821)) (lf 9224435015574619766954) (lf 126454307012636)) (node (node (lf 1351717) (lf 9371954912317672259668) (lf 1351717) (lf 1351717)) (lf 1062970472097464460) (lf 9372063017957162926262) (lf 123158187999296))) (node (node (node (lf 11074183301) (lf 1116978477548830748) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 1130494776672829472) (lf 1466419) (lf 1466419)) (lf 66526963769429) (lf 3473717)) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 7969786150348663422988) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1925347) (lf 3482023)) (node (node (lf 121506572181645) (lf 9372062984415078187066) (lf 121506572181645) (lf 121506572181645)) (lf 127008023044291) (lf 110621361578709332567638062) (lf 17046683688)) (node (node (lf 127005875298467) (lf 1144031961552912470) (lf 127005875298467) (lf 127005875298467)) (lf 16040714439) (lf 1040505) (lf 126457528238156))) (node (node (node (lf 614411) (lf 900825483422728232) (lf 614411) (lf 614411)) (node (lf 1387139475112869908) (lf 1130500274902138922) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1117015867454570708) (lf 3227973)) (node (node (lf 10182981046450943836164) (lf 981883682330198068) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139650863153310) (lf 7969741118750436147220) (lf 139650863153310) (lf 139650863153310)) (lf 61029808136231) (lf 3383707)) (node (node (lf 10671579287) (lf 1035933474928508992) (lf 10671579287) (lf 10671579287)) (lf 1646791) (lf 1666396739890462770) (lf 12080513076)) (node (node (lf 58827831894059) (lf 9150639026026098540640) (lf 58827831894059) (lf 58827831894059)) (lf 14430150867) (lf 3318163) (lf 139652339056726)))) (node (node (node (node (lf 548875) (lf 17046683760) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1130500272888872972) (lf 95119232770189) (lf 95119232770189)) (lf 121510330671253) (lf 3162395)) (node (node (lf 7527046286980976582794) (lf 1035951066443415592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639127) (lf 6272559594774731063308) (lf 12416639127) (lf 12416639127)) (lf 15101305037) (lf 3490133)) (node (node (lf 118209782145171) (lf 9150593966940080570422) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235375299) (lf 792718203121172506) (lf 15235375299) (lf 15235375299)) (lf 1925227) (lf 1117004867103031372)) (node (node (lf 2885984291) (lf 8486511192379956658252) (lf 2885984291) (lf 2885984291)) (lf 8634058124478159274122) (lf 7986798647) (lf 119859250413626))) (node (node (node (lf 1089541) (lf 9150449837458353291292) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 1130534358420930582) (lf 62125695672361) (lf 62125695672361)) (lf 1108004270019068054) (lf 3326247)) (node (node (lf 2214731789) (lf 918828889500385324) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023593) (lf 7305631306099873546252) (lf 66524816023593) (lf 66524816023593)) (lf 794719) (lf 3359079)) (node (node (lf 8043618172539944263818) (lf 8634058113476532584506) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758931077) (lf 7969822193439333613606) (lf 13758931077) (lf 13758931077)) (lf 15906726061) (lf 11543085096)) (node (node (lf 11611185315) (lf 1117009263874408532) (lf 11611185315) (lf 11611185315)) (lf 647243) (lf 136905708208312) (lf 139650862661696))) (node (node (node (lf 319495) (lf 1008900880973791272) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 137999447474208) (lf 12282405043) (lf 12282405043)) (lf 12691900407449987498056) (lf 3408183)) (node (node (lf 10134659219) (lf 9372062976718496792620) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 6125012668180596998164) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15504007363) (lf 3506547)) (node (node (lf 990878240020267148) (lf 8265060184905422045248) (lf 990878240020267148) (lf 990878240020267148)) (lf 1035945575865450695) (lf 140203773452495) (lf 116559775957036)) (node (node (lf 15436529831) (lf 1035947768579670106) (lf 15436529831) (lf 15436529831)) (lf 7584096333) (lf 991345) (lf 117661971955796))) (node (node (node (lf 1663115) (lf 1008916274136809512) (lf 1663115) (lf 1663115)) (node (lf 101716973740181) (lf 1130534359763107882) (lf 101716973740181) (lf 101716973740181)) (lf 1794139) (lf 3227975)) (node (node (lf 99516339626117) (lf 9372062981116543303732) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953509409) (lf 7969786154746709934100) (lf 35737953509409) (lf 35737953509409)) (lf 15504007367) (lf 837755301926486044)) (node (node (lf 10625612834976808796176) (lf 1144019866925006912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1777865) (lf 2023603) (lf 105565330604086)) (node (node (lf 129204227498147) (lf 1053968764158951526) (lf 129204227498147) (lf 129204227498147)) (lf 14698602707) (lf 3195149) (lf 14630649946)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880736284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 1130534357749841932) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 990909030104334484) (lf 3326235)) (node (node (lf 385041) (lf 126451354222632) (lf 385041) (lf 385041)) (node (lf 16577388711) (lf 7305577262904345001996) (lf 16577388711) (lf 16577388711)) (lf 14832738461) (lf 3342681)) (node (node (lf 117659959279767) (lf 1053942375879884854) (lf 117659959279767) (lf 117659959279767)) (node (lf 11953832472922519257092) (lf 7969741127546529169444) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1630361895557480490) (lf 1117021359777448042)) (node (node (lf 12013838499) (lf 9150621000632472748108) (lf 12013838499) (lf 12013838499)) (lf 42336231399437) (lf 16712130775) (lf 12483166266))) (node (node (node (lf 4630683653) (lf 8486511165991677591580) (lf 4630683653) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 1130496975293464602) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1777753) (lf 3440941)) (node (node (lf 270353) (lf 963864885774172204) (lf 270353) (lf 270353)) (node (lf 136902151184565) (lf 7453223273088327909388) (lf 136902151184565) (lf 136902151184565)) (lf 15101296856) (lf 3359083)) (node (node (lf 18143888236565) (lf 8634112156672061128762) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 7231916403891613597738) (lf 56630687899719) (lf 56630687899719)) (lf 1957999) (lf 13422362664)) (node (node (lf 11611185285) (lf 981902374027870294) (lf 11611185285) (lf 11611185285)) (lf 5302214727) (lf 2056379) (lf 119860189937736))) (node (node (node (lf 13422952580) (lf 1116987273641295912) (lf 13422952580) (lf 13422952580)) (node (lf 12550856883) (lf 1130514568150859812) (lf 12550856883) (lf 12550856883)) (lf 123709622509769) (lf 3391803)) (node (node (lf 10403111059) (lf 8265042163909842763828) (lf 10403111059) (lf 10403111059)) (node (lf 12953510047) (lf 6125039689778361270292) (lf 12953510047) (lf 12953510047)) (lf 1941731) (lf 3408249)) (node (node (lf 2214846487) (lf 8634031095177303195712) (lf 2214846487) (lf 2214846487)) (lf 48933166964805) (lf 139654017630414) (lf 136350985551916)) (node (node (lf 31339370061861) (lf 1117012562409291866) (lf 31339370061861) (lf 31339370061861)) (lf 12396716473472877428752) (lf 925761) (lf 14227996756))) (node (node (node (lf 81000833945388945089052676) (lf 1117004865827602472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101167217918100) (lf 1130534360702631992) (lf 101167217918100) (lf 101167217918100)) (lf 1558295504352788506) (lf 3162443)) (node (node (lf 810733704834072708) (lf 9371810780636921724982) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288670369) (lf 828743701605318676) (lf 106115288670369) (lf 106115288670369)) (lf 16040911015) (lf 1116978478823964700)) (node (node (lf 106113677910173) (lf 918844282663174216) (lf 106113677910173) (lf 106113677910173)) (lf 99740291179273090748661770) (lf 1859795) (lf 117659958689846)) (node (node (lf 1053944578930204810) (lf 9372063008604333998182) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14698569875) (lf 3211535) (lf 128657893703776)))) (node (node (node (node (lf 1597573) (lf 8264916049926136627228) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 1130534358286712852) (lf 3288719399) (lf 3288719399)) (lf 52232775720983) (lf 3244321)) (node (node (lf 1187979) (lf 136347495825448) (lf 1187979) (lf 1187979)) (node (lf 35737953558581) (lf 8781316788803793485836) (lf 35737953558581) (lf 35737953558581)) (lf 69825498701911) (lf 3473755)) (node (node (lf 85232590831888008332066826) (lf 864793390553235514) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 7231916400593078714404) (lf 13758931139) (lf 13758931139)) (lf 131407411765419) (lf 109961632350236)) (node (node (lf 15235080355) (lf 963886876006727764) (lf 15235080355) (lf 15235080355)) (lf 121509793800333) (lf 17114783927) (lf 112163071557696))) (node (node (node (lf 1613957) (lf 1035913683719208988) (lf 1613957) (lf 1613957)) (node (lf 105564995944592) (lf 1130514567479771162) (lf 105564995944592) (lf 105564995944592)) (lf 53332287348809) (lf 3309873)) (node (node (lf 11879456909) (lf 8486511174787770613804) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261812) (lf 7453250294686092181516) (lf 136352328261812) (lf 136352328261812)) (lf 123709823844512) (lf 3539307)) (node (node (lf 1279039888305635340) (lf 1053944574903140410) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217821735768159698950) (lf 7453367412465659838520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574767) (lf 15033172008)) (node (node (lf 88858040197222780681601030) (lf 1035945569556414550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449731143) (lf 16779149532) (lf 13422690376))) (node (node (node (lf 1138699) (lf 100063074762792) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 1130512369261789222) (lf 12550824083) (lf 12550824083)) (lf 136904298930389) (lf 3522875)) (node (node (lf 14161240211) (lf 9150503893848021368884) (lf 14161240211) (lf 14161240211)) (node (lf 17114292383) (lf 7969714097152671875092) (lf 17114292383) (lf 17114292383)) (lf 1941669) (lf 3539321)) (node (node (lf 6375596055) (lf 9150566950839874437184) (lf 6375596055) (lf 6375596055)) (lf 13490512069) (lf 974947) (lf 112162266251316)) (node (node (lf 32438747504683) (lf 1035951067114553440) (lf 32438747504683) (lf 32438747504683)) (lf 6107603027) (lf 3195139) (lf 126458199326806))) (node (node (node (lf 95118293082253) (lf 116555749425192) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 1130534361910591562) (lf 1499191) (lf 1499191)) (lf 1126020867820175514) (lf 3178833)) (node (node (lf 7822230220957683957892) (lf 918834387058524214) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033746499) (lf 7231844337501482516506) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 1053944576715079738)) (node (node (lf 123705863938193) (lf 963880278936961096) (lf 123705863938193) (lf 123705863938193)) (lf 129206375243971) (lf 2023543) (lf 12214730806)) (node (node (lf 26941055131685) (lf 1144050653250650224) (lf 26941055131685) (lf 26941055131685)) (lf 1531272257522516036) (lf 3326223) (lf 128658296356966))))) (node (node (node (node (node (lf 548871) (lf 136355146301546) (lf 548871) (lf 548871)) (node (lf 1351104630041640972) (lf 1130493675819008012) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 119311307530389) (lf 3227927)) (node (node (lf 6346382602072256233604) (lf 1053962166686400552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 5903624713299868942348) (lf 101717107957927) (lf 101717107957927)) (lf 14832853197) (lf 3375445)) (node (node (lf 10256777044238822162438) (lf 981884781841825846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161600707) (lf 6494019610548032061466) (lf 14161600707) (lf 14161600707)) (lf 16711999689) (lf 963880277192015879)) (node (node (lf 1008911880453079184) (lf 1035937872975020104) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8634004080183119200394) (lf 8523800663) (lf 112162668904506))) (node (node (node (lf 1597587) (lf 819740901605031964) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 1130496975025029142) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 3227943)) (node (node (lf 1695903) (lf 864785693971841068) (lf 1695903) (lf 1695903)) (node (lf 35737953542185) (lf 7969687071156861091852) (lf 35737953542185) (lf 35737953542185)) (lf 105785658223678075989245982) (lf 3318163)) (node (node (lf 120409073885339) (lf 9150503897146556252218) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853765) (lf 7231952430489609371686) (lf 117111478853765) (lf 117111478853765)) (lf 9224444022773874507946) (lf 10469900316)) (node (node (lf 29140078370853) (lf 1035944470044786772) (lf 29140078370853) (lf 29140078370853)) (lf 8707854107422429315212) (lf 2039929) (lf 128655746220096))) (node (node (node (lf 13221666949) (lf 1144000075715706908) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 1130496975696117792) (lf 3691421747) (lf 3691421747)) (lf 66526426865737) (lf 3506485)) (node (node (lf 1543675923) (lf 1053936878321745964) (lf 1543675923) (lf 1543675923)) (node (lf 12550824107) (lf 7231952416195958210572) (lf 12550824107) (lf 12550824107)) (lf 1859779) (lf 3359091)) (node (node (lf 720662262378037388) (lf 7896107289032050409536) (lf 720662262378037388) (lf 720662262378037388)) (lf 963883583378350274) (lf 110621361574202983892762670) (lf 98967589650476)) (node (node (lf 12215181474) (lf 1008926170815397978) (lf 12215181474) (lf 12215181474)) (lf 130855776895174) (lf 1040497) (lf 128656551526476))) (node (node (node (lf 1155211) (lf 105560632983592) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 1130512369530224682) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1117012018962530504) (lf 3342661)) (node (node (lf 99516339626131) (lf 1008905280094470196) (lf 99516339626131) (lf 99516339626131)) (node (lf 139650863120542) (lf 6789167512429386874900) (lf 139650863120542) (lf 139650863120542)) (lf 13208400242012121219142) (lf 15033171975)) (node (node (lf 1302683) (lf 1053947873438023744) (lf 1302683) (lf 1302683)) (lf 14564270277) (lf 2056439) (lf 136351522422836)) (node (node (lf 90067113590792198824411146) (lf 1117015860944175200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698586323) (lf 3350935) (lf 123159932829786)))) (node (node (node (node (lf 286739) (lf 139654620758136) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1130512367516958732) (lf 97318390243469) (lf 97318390243469)) (lf 990910679573217476) (lf 3195163)) (node (node (lf 7527046286980775231620) (lf 1053965465221333032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388647) (lf 6493920523659648335884) (lf 12282388647) (lf 12282388647)) (lf 15101304989) (lf 3539285)) (node (node (lf 100066162565266) (lf 9371954895824997842998) (lf 100066162565266) (lf 100066162565266)) (node (lf 1613893) (lf 7969822186842263846938) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 116557561593940)) (node (node (lf 2886000675) (lf 1008918474234003532) (lf 2886000675) (lf 2886000675)) (lf 1679437) (lf 7986667575) (lf 123157785346106))) (node (node (node (lf 1409392645) (lf 8265096193911231774748) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 1130491477735243802) (lf 62126769446957) (lf 62126769446957)) (lf 9076770979996205891734) (lf 3457321)) (node (node (lf 3288473613) (lf 9150503889449974857772) (lf 3288473613) (lf 3288473613)) (node (lf 106115288719541) (lf 7969714092754625363980) (lf 106115288719541) (lf 106115288719541)) (lf 6510338081) (lf 3408231)) (node (node (lf 8043618171440365453450) (lf 981886980865081402) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295801989) (lf 828753597209968678) (lf 14295801989) (lf 14295801989)) (lf 1941709) (lf 12080021544)) (node (node (lf 12148056227) (lf 1144030862041284692) (lf 12148056227) (lf 12148056227)) (lf 647239) (lf 2089211) (lf 112163608428616))) (node (node (node (lf 581639) (lf 1035922479140667432) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 1130534359092019232) (lf 12550840499) (lf 12550840499)) (lf 12691900407449987481672) (lf 3424567)) (node (node (lf 10403094675) (lf 819754095744565300) (lf 10403094675) (lf 10403094675)) (node (lf 12953542839) (lf 7231817312605183361044) (lf 12953542839) (lf 12953542839)) (lf 15504007331) (lf 3539315)) (node (node (lf 990879889489035404) (lf 918839884616663104) (lf 990879889489035404) (lf 990879889489035404)) (lf 1035945575865442498) (lf 139654017663206) (lf 117659287601196)) (node (node (lf 26940786663461) (lf 9150621008329054142554) (lf 26940786663461) (lf 26940786663461)) (lf 7584096329) (lf 991329) (lf 123159530176596))) (node (node (node (lf 1155085) (lf 109958679560232) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 138000521216048) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 3260743)) (node (node (lf 117108525670533) (lf 8264979114614571089974) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526449) (lf 7231952420594004721684) (lf 12953526449) (lf 12953526449)) (lf 15504007335) (lf 864776899690758172)) (node (node (lf 10625756950164884652048) (lf 9372062987713613070400) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1663051) (lf 2056419) (lf 109963377180726)) (node (node (lf 129205167038635) (lf 9150639029324633423974) (lf 129205167038635) (lf 129205167038635)) (lf 14430134467) (lf 3244301) (lf 136354072559706)))) (node (node (node (node (lf 1138821) (lf 85769423487004) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 1130485979774369812) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 990910679573102740) (lf 3375389)) (node (node (lf 385055) (lf 1117019159478976552) (lf 385055) (lf 385055)) (node (lf 16577388695) (lf 7453151215494289850380) (lf 16577388695) (lf 16577388695)) (lf 8265136760400524181660) (lf 3359067)) (node (node (lf 1269787) (lf 1116992771199991862) (lf 1269787) (lf 1269787)) (node (lf 11953868503918762827780) (lf 6789167521225479897124) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 131407546245323) (lf 136348770959472)) (node (node (lf 15235063971) (lf 9150639015030982262860) (lf 15235063971) (lf 15235063971)) (lf 5167947789) (lf 16712130743) (lf 136351925076026))) (node (node (node (lf 1155205) (lf 1008892085954936860) (lf 1155205) (lf 1155205)) (node (lf 91882494649641645491191824) (lf 1130500273828397082) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 53332287348821) (lf 3457325)) (node (node (lf 401425) (lf 8265123224305089069100) (lf 401425) (lf 401425)) (node (lf 105565532897460) (lf 7969732107153134878732) (lf 105565532897460) (lf 105565532897460)) (lf 123709823844512) (lf 3391851)) (node (node (lf 18143888236557) (lf 1035930176393625658) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 7969786166841337839658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856929895) (lf 13690830888)) (node (node (lf 12148056197) (lf 9150566962934502342742) (lf 12148056197) (lf 12148056197)) (lf 6375989323) (lf 2056429) (lf 123158724870216))) (node (node (node (lf 1638532) (lf 1144008871808172072) (lf 1638532) (lf 1638532)) (node (lf 12282388643) (lf 1130534359360454692) (lf 12282388643) (lf 12282388643)) (lf 136904298930391) (lf 3440955)) (node (node (lf 12013723795) (lf 900818889037381684) (lf 12013723795) (lf 12013723795)) (node (lf 17114341559) (lf 6789122476433113088020) (lf 17114341559) (lf 17114341559)) (lf 1859749) (lf 3424633)) (node (node (lf 6375612447) (lf 954868681635692608) (lf 6375612447) (lf 6375612447)) (lf 5973286983) (lf 1144045712696983758) (lf 100067638165556)) (node (node (lf 10920724719606218145828) (lf 1144034160576168026) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12396716473472877395984) (lf 794689) (lf 136353669906516))) (node (node (node (lf 81000834017446539126980612) (lf 963886874261880872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828761849185206420) (lf 1130534361507938372) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410684874907) (lf 3195211)) (node (node (lf 954848892909928580) (lf 7896107283534492270646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115221553312) (lf 6493947550754970746902) (lf 106115221553312) (lf 106115221553312)) (lf 16577781959) (lf 109955994943499)) (node (node (lf 123705863954589) (lf 954873079682203720) (lf 123705863954589) (lf 123705863954589)) (lf 99740291233317385855918090) (lf 1859763) (lf 119858981978166)) (node (node (lf 8633913990596238000266) (lf 1117021358502314090) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8043744303020015894674) (lf 3244303) (lf 15033303136)))) (node (node (node (node (lf 1204363) (lf 8633850931400998748188) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1130488178931875862) (lf 7449485359) (lf 7449485359)) (lf 48934106488855) (lf 3277089)) (node (node (lf 1302673) (lf 810742498443296812) (lf 1302673) (lf 1302673)) (node (lf 31339772813353) (lf 6125012663782550487052) (lf 31339772813353) (lf 31339772813353)) (lf 69825364451415) (lf 3490139)) (node (node (lf 85232590957988797898440714) (lf 9150449853951027707962) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14295802051) (lf 7969786163542802956324) (lf 14295802051) (lf 14295802051)) (lf 129207851638955) (lf 116558702215196)) (node (node (lf 12013887651) (lf 981901274516242516) (lf 12013887651) (lf 12013887651)) (lf 1062970472097464516) (lf 16577781975) (lf 116561118134336))) (node (node (node (lf 10000375941) (lf 9150620974244193681436) (lf 10000375941) (lf 10000375941)) (node (lf 12886352044) (lf 137999044821018) (lf 12886352044) (lf 12886352044)) (lf 66526963769431) (lf 3375413)) (node (node (lf 1319057) (lf 8634085127377715462188) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 7969759128750899150860) (lf 1531963) (lf 1531963)) (lf 1859683) (lf 3285391)) (node (node (lf 88521223397517) (lf 9371999934020294885434) (lf 88521223397517) (lf 88521223397517)) (node (lf 118210990497987) (lf 8781623057767711047736) (lf 118210990497987) (lf 118210990497987)) (lf 69826438324327) (lf 15704342568)) (node (node (lf 88859811084653856798556166) (lf 9150621006130030886998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7449862223) (lf 2089087) (lf 136352864600136))) (node (node (node (lf 106507) (lf 1116992771199516712) (lf 106507) (lf 106507)) (node (lf 6863008549520194945170) (lf 1130514568285077542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 136903762026697) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 954862084565925940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114259615) (lf 7453223277486374420500) (lf 17114259615) (lf 17114259615)) (lf 1613989) (lf 3187075)) (node (node (lf 10805829787) (lf 1008911877164236864) (lf 10805829787) (lf 10805829787)) (lf 13490512069) (lf 974931) (lf 123157382692916)) (node (node (lf 58827026571307) (lf 9150621011627589025888) (lf 58827026571307) (lf 58827026571307)) (lf 6107619411) (lf 3219847) (lf 128657222615126))) (node (node (node (lf 112710479126669) (lf 1117009263874179112) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772698647) (lf 1130534362850115672) (lf 31339772698647) (lf 31339772698647)) (lf 9224362949183415074970) (lf 3211601)) (node (node (lf 954862087519248516) (lf 954863184077553718) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13356277955) (lf 7305631313796454940698) (lf 13356277955) (lf 13356277955)) (lf 131407143297191) (lf 102263910432826)) (node (node (lf 123708011454621) (lf 9150548940839411433544) (lf 123708011454621) (lf 123708011454621)) (lf 129207314784459) (lf 8523817079) (lf 136351656640566)) (node (node (lf 26941055131661) (lf 1130484879725854732) (lf 26941055131661) (lf 26941055131661)) (lf 1531272257522515988) (lf 3195157) (lf 15435956326))))) (node (node (node (node (node (lf 155659) (lf 139653681234026) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1130494775330652172) (lf 97318390292645) (lf 97318390292645)) (lf 117112149942421) (lf 3277079)) (node (node (lf 7526974222789667537028) (lf 119854284357672) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957911) (lf 6051198665889813790732) (lf 101717107957911) (lf 101717107957911)) (lf 14832853149) (lf 3391829)) (node (node (lf 10256777044239291965446) (lf 8634085132875273601078) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235342531) (lf 8781415875692177211418) (lf 15235342531) (lf 15235342531)) (lf 2040009) (lf 1008916274136809479)) (node (node (lf 1335331) (lf 1053952271484534856) (lf 1335331) (lf 1335331)) (lf 8634058124478226456714) (lf 8523800631) (lf 116560715481146))) (node (node (node (lf 1597603) (lf 837755300114546716) (lf 1597603) (lf 1597603)) (node (lf 35737416622125) (lf 1130500273559961622) (lf 35737416622125) (lf 35737416622125)) (lf 1108004270019068102) (lf 3260711)) (node (node (lf 113260302041226) (lf 9150449846254446313516) (lf 113260302041226) (lf 113260302041226)) (node (lf 66524816023605) (lf 6125039685380314759180) (lf 66524816023605) (lf 66524816023605)) (lf 1843297) (lf 3342687)) (node (node (lf 6862900449933387776138) (lf 954865383100809274) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13490495621) (lf 7305739406784581795878) (lf 13490495621) (lf 13490495621)) (lf 1941739) (lf 136349911810076)) (node (node (lf 88253503491431971867082756) (lf 1053958868554301524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1062970472097415308) (lf 1693419988264353848) (lf 12885819456))) (node (node (node (lf 13221798021) (lf 9372062967922403770396) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 1130500274231050272) (lf 3959857203) (lf 3959857203)) (lf 66526963769417) (lf 3522869)) (node (node (lf 1812111379) (lf 1116987273641852972) (lf 1812111379) (lf 1812111379)) (node (lf 12550824091) (lf 7453313345080875483148) (lf 12550824091) (lf 12550824091)) (lf 1859747) (lf 3391859)) (node (node (lf 990879889489084564) (lf 8265042170506912530496) (lf 990879889489084564) (lf 990879889489084564)) (lf 1035941177416278210) (lf 140203773485287) (lf 102266124582956)) (node (node (lf 15436406946) (lf 9150593986731289870426) (lf 15436406946) (lf 15436406946)) (lf 6510190665) (lf 1040481) (lf 13691125836))) (node (node (node (lf 1269899) (lf 1116998268757737512) (lf 1269899) (lf 1269899)) (node (lf 1387139475112755220) (lf 1130514568553513002) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1117015867454570696) (lf 3162439)) (node (node (lf 117108525670547) (lf 1116991671688364084) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650460467358) (lf 7453250299084138692628) (lf 139650460467358) (lf 139650460467358)) (lf 13208400242012121219110) (lf 15033171979)) (node (node (lf 1302679) (lf 9150639008433912496192) (lf 1302679) (lf 1302679)) (lf 14564270277) (lf 2023651) (lf 139650057355316)) (node (node (lf 90068884478223274941366282) (lf 1144037459111051360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916739) (lf 3547567) (lf 126458467762266)))) (node (node (node (node (lf 548883) (lf 774704900767809564) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 1130514566540247052) (lf 792728653582860428) (lf 792728653582860428)) (lf 990910679573217428) (lf 3244315)) (node (node (lf 139275) (lf 123152819290152) (lf 139275) (lf 139275)) (node (lf 12282388631) (lf 6789068428839538032652) (lf 12282388631) (lf 12282388631)) (lf 14832804045) (lf 3178841)) (node (node (lf 117658348609682) (lf 1035927977370370102) (lf 117658348609682) (lf 117658348609682)) (node (lf 46734412161093) (lf 6789149504627947126816) (lf 46734412161093) (lf 46734412161093)) (lf 1630363545429098570) (lf 1008923970718318603)) (node (node (lf 11208532131) (lf 9150593979034708475980) (lf 11208532131) (lf 11208532131)) (lf 5167996997) (lf 17114800375) (lf 126456320278586))) (node (node (node (lf 2483134469) (lf 954848890426392604) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446953) (lf 1130493676758532122) (lf 62126769446953) (lf 62126769446953)) (lf 1108004270018969750) (lf 3195179)) (node (node (lf 139277) (lf 8265096202707324796972) (lf 139277) (lf 139277)) (node (lf 136901614297269) (lf 6125057699778824273932) (lf 136901614297269) (lf 136901614297269)) (lf 6510288929) (lf 3424615)) (node (node (lf 8043618172539877081226) (lf 1008908578629353530) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7822338331541218279556) (lf 8781478932684030279718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941677) (lf 12214255656)) (node (node (lf 99517413499013) (lf 9372062998708729348180) (lf 99517413499013) (lf 99517413499013)) (lf 778319) (lf 2056427) (lf 116561655005256))) (node (node (node (lf 1179780) (lf 1053936877918584872) (lf 1179780) (lf 1179780)) (node (lf 12148170915) (lf 1130496975964553252) (lf 12148170915) (lf 12148170915)) (lf 123709622509781) (lf 3522871)) (node (node (lf 12013707411) (lf 837768494254080052) (lf 12013707411) (lf 12013707411)) (node (lf 12953542815) (lf 7305604288900155785236) (lf 12953542815) (lf 12953542815)) (lf 15772442819) (lf 3252619)) (node (node (lf 1302559) (lf 9150503900445091135552) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 131407344877774) (lf 126455380754476)) (node (node (lf 31338833174565) (lf 1053962167089184858) (lf 31338833174565) (lf 31338833174565)) (lf 12396644405983100600336) (lf 991297) (lf 126458065109076))) (node (node (node (lf 42334217805837) (lf 1008918473160097832) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 1130534360165761072) (lf 101716973625493) (lf 101716973625493)) (lf 1558297154224275530) (lf 3293511)) (node (node (lf 117110136348821) (lf 837769593765707830) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526433) (lf 7305739396888977145876) (lf 12953526433) (lf 12953526433)) (lf 16577847527) (lf 1008892087766876188)) (node (node (lf 87046201075363972919820304) (lf 7822338331533634011208) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 58829979623499) (lf 2056403) (lf 112162400469046)) (node (node (lf 837764100167843978) (lf 1117019159479058534) (lf 837764100167843978) (lf 837764100167843978)) (lf 14430134419) (lf 3326221) (lf 139652607492186)))) (node (node (node (node (lf 1204357) (lf 1116978477548240924) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1130488178797658132) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1761367) (lf 3178785)) (node (node (lf 647215) (lf 128650377510952) (lf 647215) (lf 647215)) (node (lf 9076626847213796245654) (lf 7969660049559096819724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690034775) (lf 3391835)) (node (node (lf 50031738724379) (lf 1144014369366868022) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 7231889378995314442276) (lf 117111478853827) (lf 117111478853827)) (lf 131407411962059) (lf 94568469331996)) (node (node (lf 11476983971) (lf 1117004865827897420) (lf 11476983971) (lf 11476983971)) (lf 112713566560397) (lf 17114783975) (lf 139650460008506))) (node (node (node (lf 1220741) (lf 9150593952646429409308) (lf 1220741) (lf 1220741)) (node (lf 91882494649641645491159056) (lf 1130504671874973722) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 48934106603593) (lf 3178801)) (node (node (lf 1187981) (lf 8634058105779951190060) (lf 1187981) (lf 1187981)) (node (lf 136351858475188) (lf 6272640659568023879692) (lf 136351858475188) (lf 136351858475188)) (lf 15101296800) (lf 3441003)) (node (node (lf 15944730714125) (lf 9150620990736868098106) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 7231952435987167510576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574827) (lf 14227767336)) (node (node (lf 810742502000967812) (lf 1008923971792142422) (lf 810742502000967812) (lf 810742502000967812)) (lf 7449731147) (lf 2056413) (lf 126457259802696))) (node (node (node (lf 1638544) (lf 98963563118632) (lf 1638544) (lf 1638544)) (node (lf 12282388627) (lf 1130496976098770982) (lf 12282388627) (lf 12282388627)) (lf 136903762043081) (lf 3473723)) (node (node (lf 14161207443) (lf 8265060178308352278580) (lf 14161207443) (lf 14161207443)) (node (lf 17114341535) (lf 7231844334202947633172) (lf 17114341535) (lf 17114341535)) (lf 15906660517) (lf 3449251)) (node (node (lf 2080595991) (lf 963875880890449984) (lf 2080595991) (lf 2080595991)) (lf 5973286981) (lf 925807) (lf 105565196386356)) (node (node (lf 1333096278779019300) (lf 9372063002007264231514) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1728595) (lf 3162371) (lf 139652204838996))) (node (node (node (lf 81000834017453136398098442) (lf 981901273039798312) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 99517749035156) (lf 1130514570432561222) (lf 99517749035156) (lf 99517749035156)) (lf 1126020867820241098) (lf 3260747)) (node (node (lf 954862087519248530) (lf 900819988549009462) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4765294659) (lf 6789149499130388987926) (lf 4765294659) (lf 4765294659)) (lf 15503777959) (lf 1116987274916986924)) (node (node (lf 123708011454623) (lf 8486466154184659615816) (lf 123708011454623) (lf 123708011454623)) (lf 99740291233317385788735498) (lf 1728691) (lf 123157516910646)) (node (node (lf 1053944578863022218) (lf 1144042956669190250) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1744981) (lf 3260687) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 774704905331245084) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1130491477466808342) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 3293473)) (node (node (lf 1695889) (lf 8264961094718503436332) (lf 1695889) (lf 1695889)) (node (lf 66524279136309) (lf 6272586616372495335436) (lf 66524279136309) (lf 66524279136309)) (lf 105784551419033653416149022) (lf 3539291)) (node (node (lf 85232590957989897410068490) (lf 7896107285733515526202) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 7969885242734605287460) (lf 117111747322053) (lf 117111747322053)) (lf 9224444023324234498250) (lf 117658213859356)) (node (node (lf 15235113123) (lf 1008922872280514644) (lf 15235113123) (lf 15235113123)) (lf 990904631520952460) (lf 16577781943) (lf 117660629778496))) (node (node (node (lf 11074117765) (lf 1053928082228723740) (lf 11074117765) (lf 11074117765)) (node (lf 11879678096) (lf 1130534358689366042) (lf 11879678096) (lf 11879678096)) (lf 66526426882121) (lf 3391797)) (node (node (lf 1450129) (lf 1008900882047959084) (lf 1450129) (lf 1450129)) (node (lf 172627285393450) (lf 6789194529629104635916) (lf 172627285393450) (lf 172627285393450)) (lf 7181492323) (lf 3309935)) (node (node (lf 121506572230797) (lf 1116994970223247418) (lf 121506572230797) (lf 121506572230797)) (lf 118211393167559) (lf 61030076833839) (lf 917544)) (node (node (lf 88859811120685952419553286) (lf 9150639020528540401750) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 13893198023) (lf 17114783983) (lf 139651399532616))) (node (node (node (lf 221195) (lf 102262098051112) (lf 221195) (lf 221195)) (node (lf 31339638464533) (lf 137999850127398) (lf 31339638464533) (lf 31339638464533)) (lf 136904298930377) (lf 3547567)) (node (node (lf 1220629) (lf 963869283820683316) (lf 1220629) (lf 1220629)) (node (lf 105565600006302) (lf 7969732111551181389844) (lf 105565600006302) (lf 105565600006302)) (lf 129757540286628) (lf 3219847)) (node (node (lf 10805829783) (lf 9150593972437638709312) (lf 10805829783) (lf 10805829783)) (lf 14564270279) (lf 974899) (lf 126455917625396)) (node (node (lf 58826892337187) (lf 9371981940512506298464) (lf 58826892337187) (lf 58826892337187)) (lf 6107586627) (lf 3252619) (lf 14362214486))) (node (node (node (lf 112711552868493) (lf 981902372551442472) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512781245968695334) (lf 138004682096734) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1126020317460381850) (lf 3244369)) (node (node (lf 1237015) (lf 8486466144289054965814) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 7969714100451206758426) (lf 13624713411) (lf 13624713411)) (lf 9076870067985174806694) (lf 1116994971498381370)) (node (node (lf 123708011454609) (lf 9371909869724328706120) (lf 123708011454609) (lf 123708011454609)) (lf 129206509461699) (lf 8121147495) (lf 139650191573046)) (node (node (lf 24741897609229) (lf 1130485979237498892) (lf 24741897609229) (lf 24741897609229)) (lf 1531270608053633044) (lf 3227925) (lf 136354877866086))))) (node (node (node (node (node (lf 286731) (lf 16643981424) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1130496974353940492) (lf 97318390292621) (lf 97318390292621)) (lf 119311307415701) (lf 3326231)) (node (node (lf 7527046280383705464964) (lf 1117012562409111592) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639143) (lf 6124985642184786214924) (lf 12416639143) (lf 12416639143)) (lf 15101305045) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 1008906379606097974) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 7305703371390492999706) (lf 14161633475) (lf 14161633475)) (lf 16644882632) (lf 112159515082828)) (node (node (lf 2617548835) (lf 954875278705459276) (lf 2617548835) (lf 2617548835)) (lf 8634058123378647646346) (lf 7986798679) (lf 117660227125306))) (node (node (node (lf 873787397950750852) (lf 864776897878818844) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 35737416605737) (lf 1130504671606538262) (lf 35737416605737) (lf 35737416605737)) (lf 972895731106496662) (lf 3309863)) (node (node (lf 1187857) (lf 7896107278036934131756) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 7231844329804901122060) (lf 66524279119913) (lf 66524279119913)) (lf 6510338137) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 963872582355566650) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295867589) (lf 7453313359374526644262) (lf 14295867589) (lf 14295867589)) (lf 15906726093) (lf 139648446742556)) (node (node (lf 99517413499043) (lf 9150639019429028773972) (lf 99517413499043) (lf 99517413499043)) (lf 1695823) (lf 16711884985) (lf 136352327729216))) (node (node (node (lf 188423) (lf 954857684640038952) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 1130504672277626912) (lf 3959873587) (lf 3959873587)) (lf 12691792317210438565960) (lf 3359031)) (node (node (lf 1812127763) (lf 1144008871808729132) (lf 1812127763) (lf 1812127763)) (node (lf 12550758555) (lf 7969822179145682452492) (lf 12550758555) (lf 12550758555)) (lf 15772475619) (lf 3424627)) (node (node (lf 990879889489084556) (lf 900825486107148352) (lf 990879889489084556) (lf 990879889489084556)) (lf 1035945575462789314) (lf 140203773485263) (lf 109962706092076)) (node (node (lf 126456052375714) (lf 8634112174264247173210) (lf 126456052375714) (lf 126456052375714)) (lf 7583932489) (lf 1040449) (lf 136353133035596))) (node (node (node (lf 1400971) (lf 963880277192015912) (lf 1400971) (lf 1400971)) (node (lf 101716973740197) (lf 138000118562858) (lf 101716973740197) (lf 101716973740197)) (lf 1117015867454554312) (lf 3211591)) (node (node (lf 117110136283283) (lf 1144013269855240244) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581121) (lf 7453277320681902964756) (lf 1581121) (lf 1581121)) (lf 16040911075) (lf 16644137080)) (node (node (lf 1318945) (lf 1116998268758130752) (lf 1318945) (lf 1318945)) (lf 1646789) (lf 2023635) (lf 102266795671606)) (node (node (lf 102815948431523) (lf 9372063005305799114848) (lf 102815948431523) (lf 102815948431523)) (lf 14295916691) (lf 3178765) (lf 128657491050586)))) (node (node (node (node (lf 548899) (lf 810733698323644444) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 137998105296908) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 972894631594852500) (lf 3277083)) (node (node (lf 139271) (lf 1117015860944044072) (lf 139271) (lf 139271)) (node (lf 12282290327) (lf 7231790286609372577804) (lf 12282290327) (lf 12282290327)) (lf 14832803997) (lf 3211609)) (node (node (lf 117659959222418) (lf 9150620988537844842550) (lf 117659959222418) (lf 117659959222418)) (node (lf 97926090784102505085681668) (lf 6789149506826970382372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1630363545429098538) (lf 1117012563684425818)) (node (node (lf 11476967587) (lf 1035940071998275660) (lf 11476967587) (lf 11476967587)) (lf 5167996941) (lf 16712130791) (lf 128655343566906))) (node (node (node (lf 4630618117) (lf 963856089681149980) (lf 4630618117) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 1130494776270176282) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1108003719927611542) (lf 3375405)) (node (node (lf 3288604689) (lf 954857686519414828) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 6789140486433576091660) (lf 136902151184567) (lf 136902151184567)) (lf 123709890961569) (lf 3539303)) (node (node (lf 1286173) (lf 9150593969139103825978) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 7969885243834116915238) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 12885426216)) (node (node (lf 12148121765) (lf 8634058128869695373398) (lf 12148121765) (lf 12148121765)) (lf 909391) (lf 2056411) (lf 117661166649416))) (node (node (node (lf 13422952580) (lf 94565516541992) (lf 13422952580) (lf 13422952580)) (node (lf 12148170899) (lf 1130511269615927332) (lf 12148170899) (lf 12148170899)) (lf 119311441764553) (lf 3359035)) (node (node (lf 14161191059) (lf 7896107282434980642868) (lf 14161191059) (lf 14161191059)) (node (lf 17114341563) (lf 7969687075554907602964) (lf 17114341563) (lf 17114341563)) (lf 15772442787) (lf 3375481)) (node (node (lf 2214846491) (lf 8486457142587358347328) (lf 2214846491) (lf 2214846491)) (lf 4899528773) (lf 139654017663182) (lf 11543642156)) (node (node (lf 31339370061863) (lf 9371999951612480929882) (lf 31339370061863) (lf 31339370061863)) (lf 12396716463577138528272) (lf 925793) (lf 128657088397396))) (node (node (node (lf 80999653353768227677749252) (lf 112157702848552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101167217918116) (lf 138001058086968) (lf 101167217918116) (lf 101167217918116)) (lf 1558297154224275482) (lf 3342663)) (node (node (lf 117110136283269) (lf 864791191529979958) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460897) (lf 7969822183543728963604) (lf 12953460897) (lf 12953460897)) (lf 16040911047) (lf 1053928084040663068)) (node (node (lf 10625756967207516225552) (lf 8265060189303468556360) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 99739700883462732043010058) (lf 2056371) (lf 116560447045686)) (node (node (lf 1053936882281627786) (lf 1144040757645934694) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14698569923) (lf 3162383) (lf 126458870415456)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 1130491477332590612) (lf 3288719403) (lf 3288719403)) (lf 52232775721031) (lf 3211553)) (node (node (lf 81605370723245044590002182) (lf 1117021358502264872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515577) (lf 666609716973174796) (lf 1515577) (lf 1515577)) (lf 69825498701915) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 7822284280641524072506) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13490495683) (lf 7969759141945038684196) (lf 13490495683) (lf 13490495683)) (lf 131407411962027) (lf 100066027552796)) (node (node (lf 12013854883) (lf 1144026463994773580) (lf 12013854883) (lf 12013854883)) (lf 121509793849485) (lf 17114783959) (lf 109964048269376))) (node (node (node (lf 1351813) (lf 8634112140179386712092) (lf 1351813) (lf 1351813)) (node (lf 106114751766673) (lf 1130512368456482842) (lf 106114751766673) (lf 106114751766673)) (lf 66526426882133) (lf 3244337)) (node (node (lf 10805715085) (lf 981879284283686956) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 6789149493632830849036) (lf 136352328261814) (lf 136352328261814)) (lf 15101264032) (lf 3457387)) (node (node (lf 18143888187405) (lf 9371981919621785370682) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848774) (lf 7969822198936891752496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 69826572574823) (lf 14630469672)) (node (node (lf 56628540153895) (lf 9150593984532266614870) (lf 56628540153895) (lf 56628540153895)) (lf 6375989319) (lf 1941725) (lf 128656283091016))) (node (node (node (lf 13422952580) (lf 954863182198259752) (lf 13422952580) (lf 13422952580)) (node (lf 12550824099) (lf 1130504672680280102) (lf 12550824099) (lf 12550824099)) (lf 123709622493385) (lf 3506491)) (node (node (lf 12013756563) (lf 918833287546896436) (lf 12013756563) (lf 12013756563)) (node (lf 17114292407) (lf 7305631310497920057364) (lf 17114292407) (lf 17114292407)) (lf 15235326117) (lf 3473785)) (node (node (lf 6375596059) (lf 981890279399964736) (lf 6375596059) (lf 6375596059)) (lf 119310502125765) (lf 7584210993) (lf 109963242962996)) (node (node (lf 1400875) (lf 8634112177562782056544) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 3187075) (lf 123159664394326))) (node (node (node (lf 81000834017453136196747268) (lf 1053958868151468072) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101167217803412) (lf 1130534361642156102) (lf 101167217803412) (lf 101167217803412)) (lf 1126020867820241050) (lf 3342667)) (node (node (lf 954862087049461892) (lf 8265060179407863906358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033730115) (lf 6125039693076896153626) (lf 5033730115) (lf 5033730115)) (lf 131407143526599) (lf 100064887177270)) (node (node (lf 106113677893777) (lf 8634040106774604464200) (lf 106113677893777) (lf 106113677893777)) (lf 113813212455107) (lf 1126035161941164210) (lf 128655075131446)) (node (node (lf 1417261) (lf 9372063010803357253738) (lf 1417261) (lf 1417261)) (lf 48933972254741) (lf 3293455) (lf 139653010145376)))) (node (node (node (node (lf 1597579) (lf 810733702350274588) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 1130493676490096662) (lf 7449468971) (lf 7449468971)) (lf 119311441649815) (lf 3326241)) (node (node (lf 1302667) (lf 819749697698054188) (lf 1302667) (lf 1302667)) (node (lf 35737953558569) (lf 7231817308207136849932) (lf 35737953558569) (lf 35737953558569)) (lf 105785658228184424664121374) (lf 3162463)) (node (node (lf 120407194837147) (lf 900822187572265018) (lf 120407194837147) (lf 120407194837147)) (node (lf 13758963909) (lf 6789167522324991524902) (lf 13758963909) (lf 13758963909)) (lf 9224444023324234498218) (lf 123155772080156)) (node (node (lf 8338730055520019054755) (lf 9150593983432754987092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1062962225558880396) (lf 16577650871) (lf 119859653066816))) (node (node (node (lf 13221601413) (lf 9371999917527620468764) (lf 13221601413) (lf 13221601413)) (node (lf 12886352016) (lf 1130493677161185312) (lf 12886352016) (lf 12886352016)) (lf 53332287332425) (lf 3424565)) (node (node (lf 11879587985) (lf 9150593961442522431532) (lf 11879587985) (lf 11879587985)) (node (lf 172627285393434) (lf 7453277316283856453644) (lf 172627285393434) (lf 172627285393434)) (lf 1892579) (lf 3342703)) (node (node (lf 88521223348365) (lf 1144016568390123578) (lf 88521223348365) (lf 88521223348365)) (lf 127008023060679) (lf 110620845065368920025317422) (lf 16643981352)) (node (node (lf 88859811120685952352403462) (lf 1117010363386036310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714443) (lf 140204511772910) (lf 123158993305676))) (node (node (node (lf 352267) (lf 1116994970222805032) (lf 352267) (lf 352267)) (node (lf 1387139475112869924) (lf 1130534359494672422) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1008925627905638600) (lf 3178821)) (node (node (lf 46732801187861) (lf 8265123228703135580212) (lf 46732801187861) (lf 46732801187861)) (node (lf 139650863153334) (lf 6789149498030877360148) (lf 139650863153334) (lf 139650863153334)) (lf 1892455) (lf 3416479)) (node (node (lf 1319071) (lf 9371954901322555981888) (lf 1319071) (lf 1319071)) (lf 14564270279) (lf 679987) (lf 128654940913716)) (node (node (lf 58827831877675) (lf 1053965465624068192) (lf 58827831877675) (lf 58827831877675)) (lf 6107586579) (lf 3285391) (lf 136353804124246))) (node (node (node (lf 95118293049477) (lf 1008923970718318632) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512781245968695318) (lf 5534689831825006821388) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 15101305051) (lf 3260753)) (node (node (lf 10256632915856606773254) (lf 963870383332311094) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 6272640667264605274138) (lf 14161584323) (lf 14161584323)) (lf 2040039) (lf 105562445316160)) (node (node (lf 864779649745649808) (lf 981894677446475848) (lf 864779649745649808) (lf 864779649745649808)) (lf 129207314768067) (lf 8121147479) (lf 105565599039546)) (node (node (lf 26941055082509) (lf 1130488178260787212) (lf 26941055082509) (lf 26941055082509)) (lf 1531272257522401300) (lf 3162391) (lf 139653412798566))))))
set_option maxRecDepth 524288 in
private def p19628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c02f85af0b5a0ed428588b503ca18b42ed85f1012e02bc515846b149107862d885ab05ca0a1c02685b10b56026c05b8b9c83b716b42d5884d10a614ec42541698cca185208bc11703b62f1a08dc15501fd045e08b809f02d1045e508811b03b224a452580a900b616d412e8a690cea05a40b2816314fa28a451e81470266031c0238bb5178216b42d58ba7012e087452f81c304f203fc2ff86010bae176c30a860b02d6046408b849703c220fa0b4c11b03b224a45258a1103ee16c42d582e105ce05a4097813317c228f20b4c0a91782016c0b486170bb617a4037802916f519d62d9811b04ba084c5348a1103b224a452580a91782016c0ed8021031a2f4c52f8a3d009208740998be71422046c0ec8929149600845e98a3d0266097453485b30426063452f821d009200940548bc100b616bc2d680a302ca0e2453e8a2914f22ed4063846b0ce9182636e860a84bb284408d81d91252292c0548bc100b607dc2d885af0b5a16ac10281f514a6005c0108025032a00b452f8bd3147a04cc03785e70bae182412e82e1014605941c48a7d145229e4063846b023109765e98a5302360764494856f05d629c413781cd1422292c2da8a3d028e04cc407825d01e228620ecc5b30b6216b4108821500ce07620edc11b0b6616c42d685ab0132026c1708237016a084410a81d9831e07d208dcbcd14d223240ec892914da07ec50880b7179a29a40ec892914da23240fd8a1100c607e4529803d010604ec51e812f03b623245e68a6903b224a453681fb1422018c0fc8a53007a020c043821700be046c3c48a7908d629f23c4c38b0b5e16b45bb839514ee29cc17a834f0f1229f2332c6db0cc91e261d5804b02ae025c2f785f30bae177433c8669079a1254199411b94da07ec508813f1432031410b805f0b5e16b408d8a7916ee29dc02583ab14fa055c33ac1190bbf025c30583738dba17c208dca6d03f6284409f8a19018a0e2c02f85af0b5a0ea41b986750bbe183c08d81df0fcd0dce02f85b10b5e0dcc0ef878883b707640ed892982be16c42d586e985de0b820edc0b314d907664648bcd14d2292c5e086e9013605940b18a7d145228f45da8bb90162031c023805f0b6216bc2d685ab174e025c0ec81db1276045c4948609092e175c30a816a974f031c0238bd88dd3292c5eb85b10b561ba45f18b9c974b16c42d58ba48dd32f5c2d885ab174a1ba2377c0bd05e51ba65e68a6911921ba45ef8ba7051e297c10e804914962f0402f8be517cd1ba62da85b10b5a018c03281470dde077c3744be78b6216ac17080a505ce0e9c0b4809717772eec30a4be58162292a5d3cbd717be09e45258bc10b6216ac514804705c20b9c1798ba701fe17fc2eb861517c605a4053823c97c704bc5f08a3d177204cc05c8a1097c316c42d7812980ca04a25dccbb90266018c5084bdf8b6216ac1724bd78b6216ac5eb8a6d05d60b8404d823897bb16c42d5815f05da0b825ebcbcd14d223240fc8a5303f62f5c5084bdb818e025c5ecc5ef0be217cc2eb85db0bba1854305860302d6046424a810097af00f45eac0b500992f4e0b18ba08c4b032408546058c0a1aec3124bd18c2e17ee36e85fa979f00dc0264bcd8b6216b45e5c06703e12e9e06080c7174d2f262f08626978f00cc02646b38dbe1aca5e2c28902152f0e31380970bc217da096c5b10b5e04b21b2c36500a52f060a685b10b5e053c0a88a3d14522efe032812c977b062c0dc412d81a204b2117c22f0c6b025c31a8bbb8db617ba5dcc12f026204cc50c8a11176f00ec0414bb58b5e16b41db83b314ee2ddc53c48c991922ec45d9ca7b00992ec62d885ab175f026c1724bad831a070a464c8c914f62de25d5c18d03892e9605e8b9d85e60b8253dc5b30ad600dc01c84dc919323245ce8ba50ac616a427f82890e8e29ec1a9835514ee29cc17d8b9a9753006401281b491932e744628b9d0b56170c4644ba7974228f25d2c5ab0a0a2e8e46485c311892e862d885af173f01940964b9d8b56231e2e085c9118d2e6e2b6856308520d1a5ccc31d0c9b123420545e58bca19325c7cb8f0c9d06660cb81990aed2e0e2488b82972f1b445cac6df0c792e4e1248270855f164c15785a89723064c01346478dc2191a5c7c6e10c752e361ec83fa8d8f090c0db827c8d271b1c2b046878daa1a1a309c6930dc2184a5c5c69b0d4e195a5c4c6e10d2512e60bd84b8970f122c0a3463f8daa18fa5c2c19d03dd2e0e0bb807b028d1756246852b064e0e6a1efc3d907be0c3c008865f0db617525c0c43516ff0f5c1fc4b7d80ce063c0f74b7b817a01325bcc36900a52d3e1808b4e96ef01a41de8301071113a62748576859316c41644b758b5616e25b9c09d01460602027c0bb009d2dc63358b6f8d7618125b6c34509d213cc2bb4b6b849609ba5b4c0a1004d064e0c881930aed109e2cd8427077a0d125b3c3bd06852d9606783f296c702ec0ae818096c302ec026469f8db61a7a5afc0c901e52d7629785b896b716342d44b59817a01425abc36700a12d5605f82f1047d2d4e1e6866516a31b6c33c4b4f80d20ef41c0442d885a159c2134b4d87d60fb42ba826f169706cc0d58026969312442dc4b47891216e25a2c36d08e12d0e06c812696832d044ce843713692d0621d844113312cfe1f283e7004d2cf60db829f03a5) (ReplayFast.packedGroup 6 0x25c1b985d88cc31b3433048b5831e0842425c0c9020919be32d866e901f2e5c12e480d9096025a3f3c03d0412063c0da45f18be2025a3c7c09707a62d442f746d38b460ad2342c3db092a11ba0f1c05f03c518f636f863c8ca300845e9462b8dbe1942311ca190c31178e05f823e8b0b1a0432d85ec8417018c05c820b1169125e2f18680846708cc40243918c8204b6360862a80b316b42d8878f0b5a1ddc34280590b5a1e8a02cc059025a2f7c0b18165146a286c13d8bad145d04b62d585b105ca04b40b181651476125c15a412d8562188c2d6823280b31a141c8856f0b0a09bc13a80dd0da60bb408b82eb025a24dc5168a3303960164517873b89e20722369c2b70b5a0ac43d145858b0a0e442d6829b0ebd1a5636f86948b0b188c2c28247072216b42e082bf0ca61b54325827d036e1b4c2e189f28da716b42e184ff13d1188e2d585ad1009125e2d785630b5616b42b688050fce125c24d87f10c461f6a342c5ab0b5a171c402462388a610a22fbc6d50da517ce2fb8096825b17cc0b2812d0512042c0648a148be7286c08b8a128bc31b7c34245dd848a09822ebc245057d0e462d6873a84bb091412f42338b82200a0f8c16305c904fe09f82f2825b058409641e1848e0afa09fc0b7027d076e04d80bb1749076605a880e822f032c5e9410582ca2f1207fc2ed017605fa02cc11700b2012410d81050ad6158c07f80af075e07c403080970bde175c2f3823309fa09740148033006e00e40ec8bcd03c2076c0e58a03149e0e4403941e183c224c4503425d8ad603fc08b8059075e07c402480af0436018404b82330be6177431181670b6616c42d5804d00a6026c5d880b505c209e40ec82ab179a0d9c26e81b5004206145e981bf09c2298c50581fb04b908ce53d836100a507c608b80590092086c2d885af0b5a16ac2f08b7706c20154029809b016a00dc1708a0d03e20b9c02d82328bc3041408b85b50b6616bc2d6856b0ac613f42f0880d00d20e241c2801905fa2f541d2480d9192155c3fd4603806e2de22f0c09d176503fe02c80ff022d15060c584e1037d1266366862283e327fc52841e183fe07ec52640ff97ba012410d85b10b5603fc026809b016a0b840ec8a0105ce2f3402d823303f6290a07fc5b5002a00cc01b803517a607645008147147e285c515813503fe072c40640598b6216ac02c816505120b9202cc10500b207c451080ff02b2297202cc5b10b5a016402e805f145e29540b181e083e3029c50240ff820a28844fe8047022e284410d85b10b5e16b42d580970bde17cc2fb85d70bba178430a86030d7a07c452a80ff14820bb416f8279141e282452c8a5d16ee296c28585570a82126c4e640ff93fa011c2d885af0b5a16ac07f810104f20b7c173816f14ba107424a849914b2273c5bb850b14b507c62d885ad00ce07c40fa81d9002e2f52508c5af0b5a0ed41dc8a5b16ee2962507c047012e24a40834a0581562f1c50249fd8182031c4fe4a09883a2972327c6e10c9d27fe0fb81f9179a29924fecbd3145d24de0a88155145524c60fc8a028c7b18f412f48c994b6138453a45e98dba17a231ac635046122d601e80828c5b1b7431648539192188a426c17b05e5212e2f786db0bcd203e031880e902f16c42d685ab126e14d449847898cde178e04b85e30bf119d62f980968cd30bd404b83350be6189e36686688c2f189c351866c8c1f0be420e833883c32e8401081f4825b0194096410583c207645e681170b6216ac51e810514c2281c10d805b0156183c0af82e105ca09e41478a230c2e19d43c48a5f10951e2602388b48ceb0eec53346178182031c5e98a308c1f2984055805b043616c42d582f314860b7c170828f029a058c5118a670c2e28c2082c11703c228f40ec85b50b6216ac02f821f141219d417982df05c209e4147814d02c6051c3c481fb109a0eec30780ab03f6041450e8a1b05d2205a426ca491476284440bc133102d0416023821f00be025c2f985dd0c0603fc08280c71475041602385af0b5a03fc082800b018e107412e8a3716ee28e23c4ca0113fa283c4ff80af008e0eec52346759412045c0f08a3d03b216c42d5815f05c20b94147867513fa1e240fc8a2514051e2602382e7043e017c3c4823381660ebc119478982b2283a33ac5ad0b5607ec33a884d144e074405d8bcf143d19d60fd82e700be011c3c48155075e19d23c4ca5f10a61e245168a2581762f3a429c5ad0b56213642688530a6a213a504c11703c228f42d885ab141229140af82e105ca09e41478a24948f031c45a4a25944a087c02f8a6b0776291c5198a5f97422f8400a81770099291e0ac8047018e291c52f4a69806a013252fc15914a7011c07f4a4b806a013a523c6030bba17cc0568096948b087c02f85b10b560bcc52282df05c202a4147814d02c628945358a330c2f0eec0998616947b0a1c5d88a298c16070a45ac8b5012d28663668602942329241748a6e8c1f086c5138a47146a011c06380af01fe183c494c60311931b342f948b58bea2dbc07f4675843602cc119c0970aae17dc11986398bc218e20f0c67503c1212e5188155144504fe031813f176d203e01980828bff1b6c2ff41e1806607823c4ca3503a228ca33ac09b178d185e0238bda8c1f289c53780470776025a305c0170099176e35d860e84bb)) (q (ReplayFast.packedGroup 6 0xd40294bfb8ab615745fd4c1d891612d260dc3e908ea2e842174c19828e051401d8086982f0dec1d14c15849e039c13a4c138a6612f42864c11862e0c940134c0f807e022a606c06300ce14b40d782129617114c5854c0b8b2e10a2361c6c30d120fe2604c6890d85301e24883a0980b196408a82be97ff11fc5ff4c0388ae102a600c24304c11136243844d16a12ffe034806508f12ff6009809900992fee1fd8bf984c22fde322868a95ff077c57f4bf587b62d125f9c4e70aed2fc60ef82c10a1e195635b865497df0fa423e4bed940a0bca585c5910b512aae09a8aaa958f2bbc5858135158d2fae0ca81c4833b00fc043419b833606742bb4a3385f628ca5f4c0c712512f9e1c1838917cb120c5d24be380c20ecc2f7428d851a042a5f0c3c106912f7e0c781ec97b7057c17782dc92d72f6c4b585c30b8e259a4b5c9f90ba225aa5eec5c10fa92f6e2e485c10b9a25a25ecc38f071a2a3a5ebc2b702be060c229817f17ab122c2584bd3878216fa5e7c46b06dd2f1e27d81c68d9700c43654bc596ee2d3c293851e9787030c0638a809253011c4944bc189922ef62ce8576977708dc297807d04212ee626e852b0a5a022a0f2c217031207e40f24bb7813a071400b8050846b155c11a4ba1877a2e825dac163058e0b725d9c2c703d92ec6226845106592e9e248808102952e961f4847681f7032c09240f581f6005407a4ba186020d125cec03f072a0bf41964b998ae613725c7c48107c610325c2c24b05912dee1f1841096f306bc13a4b71849609d25b3c32116b30f842074b578642104a5a8c3e1081909ce124827296870c9c26e4a7d971e177253dc4c10a3929e6241837b08e929de26284c3004d29d61f1847494e716ac24489cc94df05e40b980a494db03b413a4a6b877e1534289c5130b71299e22684b094cb09141604a638bee1ad2530c3bf0a99297e1ec847083e30b1c0f84a5d809219b43138bc90cea001c0dd4a5b84b6296600a81b486af0bec1ab8342940328042724a55807e0212307c5e90ccd041e023841d0c1e2dc40834a518916052a527c033010929360b080d10249292606b824b0249291e05e8a4580722d5a521c161021529061f4847f08e928fe1268270947b02b4017839300e51b8629286e0939f049409480d908e913e626789ce89ef13dc27c8576947712342dc4a39891e16e251bc5990b7d0c0e18283030aed1a5e349869708d908e605f82ef047128d6124826e94670d641a24a31875a17ba517c02101e128b629385209457151c2df4a27820a00540264a2389de0d12510c4690239287e177823e859b0b340524a1d81e603ec066826e9263113c1f08b9890a70bd419946e18982148236fc24505791b761c980708db7169c15b4605895a05aa0dfc1010c0a06fa36ac2fb06591b3620e81068d970fdc07046c98bb218ea360c5970b7d1afe323863a8d7b13642dc46bb87b20c341fc46178c2e0cd21efc0490dbd06f602481bc87bb0f741ef4427884e10a2356c3ad10a51a9e03089308a83012c2a0460f8766183a0dcc049037101ce02d807280ef016c03b41e580be079208cc05d0231047602e811c866b012c19a406f80b601ba1b8c06106e10cce02583328673012c19c433780960cda0dfc049037d06ee02481ba820f011c0834101808e0402081c04702050dbe030836e80e3016c038407580b601d21bac06106e91a4e36a86928ce31b54356464b8daa192a2fec6cd0bf917be36d85ee8cbb1b6c33846598cba1962322c65d0c891a6e353869a8d131a9c34446b78d821ada2ecc6e10bb11ac637086b08d531b84354465b8cb61afa352c65b0d491a4632d86908d03196c34046638cb6198a351c6a30d791a8635d86a08c371aec30d40118dba0042310c6dd0c41158636585608d871b242b045d98d861582008c5d9002127fe02489fe8237031c023811a81ff057c07f4a1b80ce2e121c0c0690701022e031808a810f018c043438380d20e0a1c3c069070d147e2d6851e83eb019c0fa41ed80ce07b20f7c06703dd07ce03381f28b7f16ac2df44778b5e11da290c5ad0a4111e62d7847888f716bc23d44758b5e11d2042c0630109020e03180828113018c04445238b5a148a28ec5ad0a39285e0328b42824f0194093412580ca0492095c065025511f62d7847c9427019c5094a1586022d9a502c03716b118960ae8624939f133401349cd8a4e16e24e3c6410c671b04319483f8a5e083a41ec15d140920de0198b60873714bc1cd48178b5e16ac2d689c7102e16ac2d68115106d205e2d685b1102d20de41f88371079271e4e789cd0a6e271a33bc65b0ced284e2d685b103e928460ae80a48beb00dc02840978bea025a506c03317a9282e01b8b7a94130d840284817902e24e2502ca050215281e0868a05802a2d8202bc03900ad0f3e2ab83ce940713c40e24a018d8a1aaa4e6c5af0b5616b44e989cd0a762722311c62302dd06f60de809693ff08745de46738dba19ca1c2c069070924ee254849e9253025c4948100871301a41c448178b5616b42d8893b0a6e16c440b4933813a08f240bc817126520de2d685350a6e205c08a883693fb027411f45f98bf2025a49bc09b047924c628583748f1f12ac3c745ef8bde025a36fcbc303751b1636f86c50ac1214e25583d2837b214c0de48c9812e2eec0b743738022) (ReplayFast.packedGroup 6 0x1fda676c2b704e133ae0a28147007603da4a2c9450ba2260221cc4390f591f5e3eb87b299d30fac5a54ce787d6321a672c3eb0aed338e2fd86668faf10d43eb443988721f22670c0e9036609d264ec24303463272361c4bd061a1b0a66fc3c9078a251a4eec53313b92e061868b8099bb172c6634cdb997a1fd266cc2cf12b5335e169895a99ab05140a480b7010d334e1ec8b44977b12fc5de4cd186321372667c44108861eca152c2a5054e1cba21fc7f50f7610fc3e94ccd85461cfa665c7bd0b821eea664c3bf1925331e2e488e2998b12f4299850e99870f84643425984ae09640134cc180ca018c0a44cbf898a067a0c1c183028d32f62e788069977174c2e787a499731fcc2e887a085670acc2d44cb78b921fca65ac29d0ee932ce2e18cb18b8a1fca657c113168932b62958b489957064c0da4ca985fa0e1a653c8650ba6223a652c1ef0591328e06e8c009943166c2bb4c9f89020f8c0228041082126ce1ec83d71365327614d825e969316c45a44c9b883a2a5a514c0bd14513266085842e97f32fe41ff45d9848616242ec4c97897a14ec2714c958b3a0a5219fc59b067e1092649c58d0b7d324601e808a98cf12146334309860e0c22647c3d507f5323601e80848d7f09f435f8c00991706dc1868b2298f32e5463c4c8986020ef41c14c878b56165c2bb4c7d813a31f2634c069004e03c46344b8b97160b02642cc850b9e17244cf4c85933a172c4d449ad935a170c2e089a8935b26ac2e489ac934326842e185c5133926864d585cf1341279e64289e70b8617044f149e7990a27942e489e6990b17142e785cb13f1256e4ad85d10b9a25762e989e292b725742e585c912b525764b385cf12b9320e1f580269903165425f84fc98ff045452f4c7d83ea00941c44c7b8882110c4c04c738ae21594212455f8da22e542f082610abe0fea477c30b09b9218e43182a305322162431c863053623ba4b4c5350a762762393c0df0e4d1ad61f685768d2708dc10a44e38662138a288c6930d6a14424afc95f0ba2174c639495f92be17142e1895a92bf25a42e7895e98f30a746004329865231de0d884dc98eb056c05248e98b92239a472c8e50b8617244744c7393ca171c4ad4af181be1c7a396c29d054e1cb2569cad309562bc2638c19503e9239647385c111c931be21f84330f5d298e53185108f130edc3c4406f815e01ba625c0bb00a908d60598234820f05640834c3d8a52312a60bc02d18791ae60ab86b89807120c60b46dd815a1b72356c0b10d591a9e1da86a68a83087c2a04283890e300a0cbc197050531561d48c54815300ac0544c31892230c24aac0d112a9290e0688a42944f02f45134a09817a2822636c163025129ee2928a7a98d713ac1b94a1b8a2e286a634c2fd0821319e09184770aea0b22632c4570961318e0bd8c1c98c3113c20542838506071a62fc18d038d2f5e1768bd698bb0efc28c854c98b7061c0e681b895fb165c1f484249557010407c4aa395462aac57e4c59890e1032527c0b5149d315e1f184768997132c0134c5585ee0e341b74c5385920b9247fc4ef11fd11ce06c8473173d314605d8960989f0b8451b82dc989b03440824c4b83d6083a1b9c5650ad615c40ccc1990389031e02e80c702aa0dca3c4c05d0096105c0ab87891231312605e8960988f0154029809d00320d0a0ddc4e103753116248814a80df04dc0374c43827602121fcc3d907f12a8e09b8131154531060ac841d02012e3e5c7832c80df07fc03740a9826e02a40384b51891e2d4261fc571082130f60ff8072987712743528606892f125c1e84c398c0e1a942504c3783160f7a61ac15102dd30ce2958b4895f719ac3138b6f0cea00140804aa98a0e12fc26e4aa195422bec09a8aa8954304dc0988aa0986314bc04083a4985f0be41b74be982aa2fa2616c4830b7130ae2968b74985314b42dc46c98d92097a602c485024605125ddc4850b712e1e5fb85dc92c714b40d78b9904dd25861b4805492ab058420f810c92330bd41a883329223061c0ddc22103751a76019869c86cb00e41b248ff87820d12413c3950def0bf41c046b988d60472184c3090aed1ade04c82fd0086009a34ec0b500a11a6622884b08cb305f425a455d877e145418483828ab729bc60e45598d6e1a6215fc57d0afe16042ae855b0ab2172c2e485cd0d3a1ae432c895511fe1bdc41382d3059e240c476847f174a044c15f482792ae23bc23f8ba505ae044c15f89188def1b0437b89610dfe23bc2a4854505b60b5c052896312320af415f81df02260454451882700f2122c53781468def1b0416982d5059e243437b88ed0a92151415e82bf014a24440ef8113022a05f444f882300f22e1a34ec69d12ab241c169895a8d3b1a7447fc8ff05a6255234ec6c1185230ac16982d5121a1bdc2a480a50d3a05f460e88228d3b0b4c16788ed1776301434e4c2b98521b0429889610dfe23bc2a4854505b60b5c052896312321434287836d06d6077c4a588a3091201f429783a098531b042988c2b05a625844ab8545148230a44b14c2b8d8214c448689030a8a29044888c2986d614325ddc53105a60b54167890d0dee23b42a48545014a04544888bf10a1e2d1444f81d7177623e2309c6450db2169209cc6130271309e2d885b8984b16542df4c2387c230862cf8576983f))) (q (q (ReplayFast.packedGroup 6 0x2126c2c5cb0b92241a6c1ca0b05e536062e787f48beb02ec2fa4d7f8ea61dbc06f87169afb172c39c46af81860564080463d8c7a19222f2c5e50d5d35ee3b085c30ec935e62e487609aef01f410a465f8cca197a5a9c3ab16a634e26bac4410fe52c260188b08939b09140ef82c089cb12344e643918b1213920e9c39103a51aa6354863a9ae711f4526842e9ae316542a285be9adf00ec0454181817606026b6c48d064e102a0b6c4ab02d935ae2d784810b7135a623f848b024d318612382bc95f3032c067847695b3123c2084ad787c2318254dc13702622a6a0c6c18d051e070a56ac58904fb06dc13e4aa7891a104a54fca9f026a04c45534a9f953e04dc57c4acd959a2a42564cac9150d2b4600c8050959f2a54567813315b12b2e565813315a92b3656b813315992b26564813315a134ce5478a8715220ee40c382f506a234ca6b3c5c910b135962e4885c9ac729640784d618b9220726afc7a901e135760ca8a029ab7066c0f64d598f76355e2e487b89aab01b43a84831808a0c6c013462382a2188c529422f80be085c0fc822e8cc7198c2f6460581621812410c821102206dc4184d53832a070a6a8c0bd047d34b60688d2c9a9f0ef4180834a9a9b297419a8d4b8012003c1ef4d378a4a34da6a4c47f08ed04460b281109a8f037c60049cd8b5a27326a2c2ab1725350e1558a34985b16bc6164d4182b604921e7c0b3079d1ba60af86e89a7f056420c8cde9a7b0edc48c4d3b8756106c48c4d3987620be419946cd82b21b32584c2f506a22c1e1fb830e95e72c1c579841d161134de260851e98af120462b4d358a320e0a342c1150d0909f6123827c987f1b442f08b7e982f14b461f84dc980713ec0e2406f805601ba11ac21b04690ca62978328968714ac5a140ab8156305a57dc52718050486242812094cf121c533439f808e2bea1cec39f0b6e0e72699c4e10c2e06ea692c237014912d623f84b499cb037c2ee4c8b849e09c2610c17d16670b54052469383ea084a03cc0790d25060e032806303050e8e0318069074529462b3856901b524fe0bd8a5091a30cac49f486b82b62e7a07bc04301ed1d562cf8ce4854b23443aa82a510d52c6e0d98c8a8ed30a843b4420183be080258bc32707491ad618d83e50821166e2cd86b48307026404f8182958301a46924abb8b5e0a62559cab316662b040fe8b1a95672acc0fc81ff15752ace55981fb162d0a661298c208243048414c4c2187d23082698c1df057934be01c80529a5b058408646dd805e1b72695c18f03e52e6e2e08b9a9a53092c1384d2782c62e7a52cc02114b1045e0a381170295349617e802697372e6c3b24cb5996a1d6a674c101000a17ba66fc0c302012e6e153874088572e6c2154307860e0e02666c29502ca04325b4cb69178233a23aac2a50ea92fa620e8be896d3092461042d987e2121416c8477070604845b44cad823e11da645cb4b1292322a2cec59d04a615da645c0e304e11ac6358850e83a7068c0e94c6f83460972633c29501aa15da5e0c59f0d692cf6071802691670fe44594983856e09ba4a4c24d049e009a49fc31b127d094e129894892bf0fa416c494984aa009a4a2c7ad08821eca49fc0ed11d523d613b827504920ada475cc1504ea0934013479b8f361e9a46ac081180d10e6637843891a7096c2bb48d18ec633343d3486b85521caa431c7a70ef60a7c39f47a9819a033c2bb479d85461ea216cc48508e90b36122824311d50ace069842a85330fc423b42518b8224fa120c1eb18ce3484260852903d6147c29083bf195a0e0418382fd04a213740d781a1004a0b3403485ad12be151416c879d038601e41208211044616e4247895b0a0a0acc2d382990b9e06bc0d088d310c621aa14cc24111a223d446a88f712920a6459e48f5920e22344c089d9131626744318c8a856715a40d782b290d7234c435894b11f221bc4a2898e90d7337c1e288f51306251443548d391ae0f144694b3d91ee25244368989128b2cf41c8825e91ab0f1c4a248d191a223541e388e292bf3484166895e84a316b412882d7178215423cec5bd0aed0b6616c80a4859b07ac26085290a42147c1df806903d614a43ce82cc9a4717245a04d218a52347e2d68d1d891616e23cec079046e08423cdc79b086e1e7268dc3ef07051f6e2e1880a8b8f1f6c2e885c710111f6e3d285c30f511f3e3ed87ce9a2b34543e94d1988861f223edc7db086a1eda68bc5c30f7925f64bc85c312f934563dd84350fbd344e68287a69a230a6c39f44b9891612e260ec2bf0b4915ee2bd857f138105ce0b98c1c9a1f17244004d0d8b92170440449b187b20f5c4d8487d87ae21f2451c5cd0b92228a685c5c90b9a1e92683c5c9134933ae0918cea97af17443dc44e38a66138a1e8c58507a1275668389d48967122c25941798916114c58584b302f22f5a684c80b0b86201a683c5c313a134162e888068ab315645a244cb8b3615dc264c4c90995340e167880a9a0316141e643c38a920f0a67fc5d3114933f636785a48d93090c14e86c899df0adc5b54cbb97ee0ff265cccb919de32ec65cc2cf197132ee2e785c5101132e665d8cb893bb025c350849c92d325a44ee89e499f7044c0a24cf98176052a67bc4bd0b1214cc272c1b709c933d62ac850c99e700941f94cf1867a1532677c7f30b86) (ReplayFast.packedGroup 6 0x2542988a7a820f00840e14095812200840e1809101262a6410f8a8918e20b1c54080230036005412c82bb018209e41478a7f01b60fc404a8a9116ee2a5c54986b90c1a286408d40958046006c00a809101262a6410f8a8918e20964163828f01b60fc4165821b1516025454989fd07110256011801b002a02440498a99043e2a246388259058e0a3c06d83ed07e229fc13c8a8101822a5c235841d020e14f44d74093812200845014091803604045438219151618d4543821d151208645458221153202440608021020227ec54b8093012a0b9437482e103ea09e412a8a8305ce0bac28b84ab18ce0a4c3118a7e812b088454c83bf15262a5c10e8a8904322a2c06082bb058e2a0423586b90c2219dc62a8a47151d024e1108a99077e2a4c54b821d1512025404980c1004216ec2a381f505760b1c540846b0d721844352849f095620f2508c5bd0a2e15da4b0cc93056d1e3e1df851517cd1e2662e8a888a730404086439f873e009400b85390e1b0d841a24539813a0cf4028439f804a0d841a3432f82a61e3a0dcc4ab02a62a441d5834d073e0da454a832f037214dc356439f8956054c0b38a9105ea0eac1a68a1f02020cd433586270d4219f43568369152a12dc20b832f093a14e4234839f0f12017c3868a81151210b41638bbe8d230f04080863500262822334c41508d212721cfca1f0096002c5238a83151e054c1a78668829b0e7c199410182020d345084101829a057c541816502c629fc5e18a970956258454a84190202181c34086910d5a17242244a1f816220f2429c34f10a5258604d89609423026c02a419b833607d248cc1f507120aec51040af815e20f60058a82865f105c69e84a10d4219aa102c20504790b4613c81c285330f041a540bf817e2842145c3a905ee0dc20dfc30100d227ec29884f518d62fac0e48d4f05322f120b4c00b150602c4197834d06d20d9c54a8a8f1a6612b417a81b91b32155c5458d5105ce06fc53f8d3b02d230d20dfc2e700162a0c25680b1075606fc26f83350cd6186c5148da702dd06fe14781c883730eac33e8627144e24620c3cc6b052227ec1458577148e2a3c17a802900162a0c063834f15260cd43358b6f05a23542005c1b9152200a452981bf150e02ec6288a45152a2a3c48c866d1792287c5458219001629fc41e8279030d06fe5b08017038a13d42788a911b3e2a620dcc3611895061e0df81870372316c0e58a8d16aa2a2a0dfca251509001e0028007037d0eee1dd8a969b4f05441478a7e8f1f0eb43c74da58a1207d26d0c037150a072c6378a8a99d319f433c8a1919d135761b0805494fb0d8427a8bb70689199e009806901322a4c0288361018e2a4231ac0bd0149031e0d280b100960ea403086351516182c0638a7c8c6b2a5c5238bd901620ea425583cd0cfa189c69c841718922a52063c3a905f2189c19a84df1a721054058804b00c2182c54b8153095610742f7809714fe19e435086ad018e34b42ab809d15022a642a8846b0b76127a310c3671a5d182e10b821904362a245438d5d153106961a78a8f007218d2081c2e902dd031e1d583cd148a2f62014c3b7152d002e3058a87043202ec0258c51148a2a5454782f500162a345128b61150a00a40c381cb075602cc69d80c70cce19b4540862d0c422f240dc8279034a0bb45da8a88801708640e7827b1a7619ac3368b6f1792040c00581b88c17367c54c80bb09e2182c0e24d9f9b42367c5454da385760b926d0c0bb143d367e05d8a45151e294c1dc8c5100aa2a541a689190c4e155c059867d07a6129c54b4a53882a326c53f8a0782ba281a239c015009d0bbe0fc81cb04610b4613c82d105de0b2c541847302a22f0c5294d9d85f20bdc5488a8f1b370d6c02b4c3780be30da5d9c1cb150a0cde27083b90166155c3018a25152a2a0c6cc83530cfa189c19b8a27882e2a5a502c4e10772189c24c8335001e06ea31ac34d00a5062e10c804907be17cc31a818503161a8c0fb8a890a7e2ecc0f685090586329230bc53f071614241c1454182ae2a5a0e6cc6f069a291c547836115220ebc27082f50c2e017c11084e10a820ee40e68a271519073613c883d1506291c54782f5009207345428a05069a0cd4058862714fb19d40f1c153152d06960c481f9034a078c2ebca7d0bad2fce2768bf2999f0d6447f443f887e25164a28ccf088a1f2a67fc71b0e3e110439247d599fe22fa393c7270fa91d2621185768e87167c21447158e921c5406f8742995b1214656481b95662a8c40d4d99875612b41a983d29b2f00641a240f9807603e26cac04301f1364e494839f1b2300341994d8f82c60b22393c7270ec9363606b812486a30fdc1a887ac99eb0a6c3984c6f817a01525abc3e119411b262c086c8957303b42478cc0953b0f5c21b83fa874714ac1d146f983be01a4031806700ca01b455c8a9d06da045437c4acf890e16e2551caa3159d0e8e246832707452b5e2458b74959b0c8456b4aa5890e115c5ab4aa188ae316237fc5cd0b921bfa358c54d0b7d11b61b68cf508d918be10081df0d6218ba376c4bd07b61762375c6eb0ba61bb24e3cc6f138e0802389c135154909fe5508acc81fb03f413f47018e0217443894b8580ce01945c24d8b804a008c12d4d8980ce01a43704c778a5a0cac63b4c3d83d630f46c3c2130172)) (q (ReplayFast.packedGroup 6 0x106c0a6409780162a0c17482970446025c0e88a85006f00dc029409785e6218204ac36900162a0c0638a930756312402a836500a60254545809d151e005c00c866d0c4e086c2ab834f038a1a8c33e83cf09be185a049ca910aae086c0058a830756287c0498a87066e138454289110c52126432d86370a7e08d411882ef0a120b9c17481f715122f2c54682c30b4e09d415c409386d2024c31b8627012b0eac1b28053151e005c1a782f5038a137c19a409380162a0c11a82e705d22a3414386da8093130426e402985f6333a007c049152200a454b8021012a2a1c168800e812330940f8400f812a2a1c0078a7f02b20124548841d01262a0406c80d70122030401089fb0d9a181c3378a1f141e017c030800915122a4c19c82c709be31c40e3851b052215da04ac09500922a4404b8a9909c2003c53f8159083a02440608a1f000e283a04ac0951516025c0078a7f020209e413d8a8d05d625841714097817e287c04b4095801e29fc0ac80491522107404880c1015e025454c8929017f008402f806115122a4c05f80d58a3207d204ac0af001e29fc0ac80491522107404884e11766025205fc0930431025e0078a7f012205640248a91083a0304494409594ba352c19c4093801e29fc02e80491522024450f83ab17d22a5a024c361002a014a007c0d11502150400d8101012a02940248a83034a2a6405f8a8b0aae0ebc08d80a7020e2a1c0688a8100ba003c0c54049834a2a641dd80d11502053c00780931526069454c811b0036040404a80a5014e041c543804900ba024406080230042025c2f985db0d46035461b85431512142448c400f801e2a4404a802309be1c3206ac0d11502053c02e80910036040404a80a5014e041c54380490bf21a040078a91034a2a6401185bb01aa137c29b8345069a1ab454b40d5820e2a1c02480d115020174048801b0202025405280a7012e176c0078a9101262a4c08d80d501a6030401189fb037a30dc13c8a8905ca0aec08e84690712146c2bb842309e60d2a007c0931526069454c811b0036040404a80a5014e041c543804901a22a0402e80d50122030401184e10772002c541814f012e17cc0de8a5d07be176c3518a97030e09e400785090672150c24d85bb1b460472049c1a51532046c00d8101012a02940538107150e01240688a8100ba02440608021076a06ec2dd81bf152213840058a83029e025c2f98c370bb61a8c54b8a890d72024c2a141bf8376025406a80d3004627ec0df834b0b2a13a20dfc1bb0b76069454c83b50036040404a80a5014e041c543804901a22a0402e8091082a2a5c0ab846b012e1a8425141bb834a2a641da801b0202025405280a7020e2a1c02480d11502017404880c1037604241728a970576055c2ef86b8837706ec54881a515320ed408d801b0202025405280a7020e2a1c0688a8101220304011834b09be06fa0ddc1a51532041c54384e1038506960d280950aa227ec08080d101a603540e681bb1526069426f84f703862a420ddc5150a3206ec2bb41cd834a025406a80d313f62fcc2a941c38236006c0808095014a029c0838a8701a22a0404880c1076206fe54b804900ba055c0de809704f2176c17282bb0d71069608d801b0202025405280a7020e2a1c02480d11502017406a80d301220304011802113f616ec2de8577152e055c0df8a93076611ac04b85f90bb61a8433b86b909460aec20a81a503ea2a2461b84df0a99069628484c706ea0a6417c8a908237025406a80d3004627ec08d8a9106c22db208dc01b020202540838a8702362a645d986351515046e04a80d501a627ec5f9811b1512154406980d517e628442a6411b8046034406980d5012a006c08080a513f6041c5438bf30236029c0248a8100ba02440eb81bb0aee2a5c0ab85f90cee069454981bf8a2a061a0ddc5bd0526314a0d2c2f908d60dd4284854c812b041c543804901a22a0402e8091074e287c04a81bb037e2a440e18a99077e2a5c549815708d606945f180970cf21a8425483d30b86127a0e1ca891766073454541bf820e2a1c50f809515120e9c04e804901a22a0402e8091077a0f0454b8a931532055c23585f90cee367435341bb943e025454480d1150203540dd8a91077a0f0454b847d15262a64235850b14f6220a0ddc107150e287c04a8a89074e01240688a8100ba0244060810103762a641df8a971526055c23580970be6176c3508bc90d7227fc15d827905ca16ec49d41bb874e03445408091152e13840ab8c36812b03445408541074e041c543804901a22a0402e8091002a025c2f986750bf2176c5e486270cee025454c81c3077a2a4427081bf001e0bd40dd8a8f1766291c54541bf874e02740df833483870344540805d01220e9c0838a870092025c2ed85f90cee02540608021152629ec0fa82bb0d722a5a0dfc34d00a102561d380c100420f041df8a91152e2a4c23586b905f202520c3c3890706120c23b411b93f62a5c1db83b315222a4c14c878f0e91041e1478106812b0dd4049c2bb1b49024604880931531024604880210386086c545809515220244010828f14fe071426f8186812b025404889fb02362a4c10e81bf153108760118021178e13ec28a8255043906fe08d8a93012200540df421d97820a6210cc2c71501046e048836b0042046c6018a988237) (q (ReplayFast.packedGroup 6 0x14bc04082128c47008467943078ace28ac18346218116303c01e82308c3b118c2cb8ba51486306a0a5c86b0295185e16381288c2b03a459e44e3897a138a308c1af0429183e2958b468c1b2e2434245db8bb609d2305c0ed14da15d456c460781da29b42ba840c8be714a428f45e5890e2dd22efc48116f50cce1d583328bb715d4208458f8a5a28e208ec081023916162968d1c8ab303b456c85498aea09c22a1c58f0b5115062438c648a7f10dc5bf43e387c6285a29ec5cb130114ee1df85be8a73356c29045358b9e24f206cc0d919a90e6e52781d909120e6a28dc06518e9145e4f18c7b1339143e03680048a1b16fc172450b8dfe1c02116c227045a2312039c3a9071e0f342c2807289fb121c20944fb967e104227bc5c9124113d62e085c9132d0fc62d7857707df0fc41f7802684572264428822b10c90f4e1d7855707a510162028b6488db12f4299846c89e32aac6ca84dc887b10f43ee44e99682278c4df84331351138629484cf03d2147a263c96913bd12a621b87d089470efc69a44a1867e183c51e42c582c60b146c6449f901e169224dc72301be1d8224cc8450b862102149c76f0ef610dc3b841438286052c2428d2685230a4c148427987b6045413c4439813a028c0bf4423877e1bda0f5c1eb09f910266b6857116850ffe18f850687bf2fdc5c643cf8b9e0ed21e0c3bf07010eee2b985710212036a1dcc7d30e4a037c3b143b58f4a1cf41518760874f249441280df11990e7e2e585c9136907f60fe847a8723173c4ca437588fe12c216cc02105b10d2e1d88c2e85170e34145433f8756214a19cc4171a790cde2278b66866b122432c431d890229d2187c161177d095612a8c6685b3005416c4285850a3452182c29d1a210c0e61d8cde85df02dc52a42e9816e310a171c04117210b862978b4885a3165c19f8cf1084907060e0819e858712245ba42bb81ba33ea14cc4430d750a4e14989ed0a7627ca149c5350a6e27aa148c9f113f214cc4fb425b81a6096a147c37b08ea0fc4079804300762bea142c285087a3462142c7ad086e1eba13ec4390fae1f2a13dca59155506660cc8294809314942ba83e507ce2d2c024840504e909e61b685590a1908d61248b6884631494024422f848e1b12111c3e914f100be017830f0cc601c2110c5a313cd087e6588808843b2f5c3cb42198b2a15242df41fd88ea04aa0f8c76b053e1e5a0f5c3030685078e00b802101e5074639087cd01be1d720e7c3a509060e241ce41cd8c0a2f4436541c387662f3a0dfc041007a05220dec1df198906ee0678c82837309f42f28390834b143c32a82bc832f29dc0d780c0831b032c093418b807602120c3c06d03be06dc55a4101835e16dc080816f973209d20b4c52104260efc4134151804a07b20a7c52903d6084a0a6c94904e9047629782148237046c0fd81fd07262c6208dc11b03fe0e4c598411b87262c52083cd230fea1f4c21987de8207037c5c383fe82030c6c195840911d5035e12780e316f1031e18e8aa6818314b426e40bf8a521472057c1df18c1025e232840c812b06b40778274812714bc46a40918a6612f4317405f872a32a202ec0b11461003e01f8ac08017152c2a883bf0a41002625584a0800f13bc5f04005800a2a640038a9106c223fc00c8052800f003c53f8c9b00162a0c0078a7f143e02bc545860b000e2a541b483ab02a2002402e8d92801302bc545860b001e29fc1d5800b1506054450f8007152a0da4004814d00bb0d3c6978a8e800f0eac0a883530836001c0048d92800b02bc545860b143e002c541800f14fe054402383af0aae0014548805d152a366420d8ce880bb2a4404a8a871766024a003c353017d001629880af1516182c0058a83001e29fc0a88361000a025c54380c100be018402e8a8915262a0450a8ba1082a137c00382790121030654b8a1f075e003c53f8047015e2a2c305800b150605442fc86a506c2155c2558497071603045498a150cd22d3a060cd2f17b1025e1b089fb09ea29f45db8197073e0c141a48755038d00161d780af1516182c50f800b1506003c53f8151008e2a341748a970956025c30e86150c7217bc11a805f000a073c5448623150e09e46a940af80162a0c33380bd01822a6405780548183002c54181010d22041c54880c7152502be5238a8f00162a0c1b081b9152d025e0578102801f002c54181e3012e003c54b409780162a0c54980c701ae2a42007c0971516291c547800b1506199c060800f0202041c54c811b06c2107c5048301152a12dc53e835510d23684543411b812e2a2c5238a8f017a002c54181b900a9041e1df8634801f003c29c40d7812e2a2c05e8d5c812f0304305800b1506003c08089fb012e2a4406b8a8d05d22a0c50f800f0202043420f8a97096e0eb437286e31191035e1b08055188e042c029809d08420a1400c8b6c812f025c3108a8e8183002c54184ab152d025e1d5804b0c16287c0078101069e0bd404b83690c0604345428415066603043138a8d0cea07443794097869e002c54180c715260eac025860b143e2a5425680c1151a0ba404b816f150e186430a81cf140a17bc6a68a9900be137c3c440c1801e041204bc60b00162a0c54a82f5069e0eac0258a1f05d2025c05f8a7f031a2a140e88169153213c40e48beb1b4e08bc54440bf82a2) (ReplayFast.packedGroup 6 0xdc69785da8e53307c01b82768d8714ac51d4671983e00dc69782750aea103a2c1c5cf0fdd132e265827089c72f8464940af815e10c414282b10f8502be40280af0f76201405784e30fb6138c40280af107a160a32ac87106da221a2c1c3c70f8d138e4028807015f02bc1588963126e23f440b817d00a90af62e1877c815f02bc4b182cf057a13fc3da876b0e621e8c3c042bd815e160c15e82b1059e258c27f89370ca90af615882cf12c613fc49b883d09c60af41e3876c89c70f1c3c142bd848e19c40ef82bd09c6194a338c7290f461d32271c6870ce2138a32ac7d90e961dc43c384bd0a6619522c1c583015d1aae23f86588b070b3c4b1876f0f0a1cd427f87a30f9902be3dc86c30fba258c15888090ef2160c35589370c5623f43a780af0f21160e2c18c9709fe1fea361c6c30f71258e4b982ae8d871f443ee82b116b625cc16783d70f221de4123858b09fe20f43fd86c30f89201640282b1100e0ac46c04805900a279c22f87c2900b117c4028b5b1b0120165ad88068c5f091c31747a3897a14cc0dc40598f46140c02c47f984de09c40208b5e8a07200c40082b10a0610c45ad8a4c8a070ac4281896310022d6c2a58b3b0ff214dc402496388ba258c40040598f4601644014a5393e6280e2e789e080b3200402c89638b9e1fc249bc963035e280c13b4059856201643e1c5a90ad2307c1384059900213fc02c87b7078e1f0a40bc2f3126e0b9202cc97305621224295883d0b72152c02c881714e129362e1880492e7180c6a1451798f6145c4b94a298b5e28a251ec47f16e9255e1f48c0a92a7019c0318212929735dc0524947835e14bc13a89470ae633424a3c1af181a09d40a68573065105be5c683f901ba0c2c0b7429992a6251c4a5829912ad244625e83d9122128c625e83d90bb128a62968bba944f16bc5dd4a2592be322457e46b58d3a291c10a4197835e30344b1826f062e0c944a44101820230340d7819716f21ad4195894884af095c0f382c98592363c0c64a21981a06bc06b8b790ae6093460880c093f327e43dc4a1f835e0c840cb485390a6258a50ec4bf16ad214e429826e929f136c61845e38356260a2acc5e302390c6e2ac8ab90636281216cc2d919d5245e02a869d183e33e247ec9cf04962dac6948ca503661ae2450c31b129103ae0e3801700a5039607580e514ed126e24d87d0837b22844a9894f037a245a468cad712b51f062b488fd06762522271cb810f8a138c3e04197982a065c06085730129156e5ff855a87a702cc1e94009875a00220b6c0b102d9185e468860b9572182a303cab90c0d10160b1861685ff0bfc2024a138b2e2f4a16cc02305b1045e2da8116942316cc509821282d305a428f41b98b1206e2147c483051d01760a9805c8013054c0044a0f8a5230f2504cbcd1ab505b60a9816c809336240244101981a04020cbcc0d032d138e2c384e2940b2c6c4754a0380862872468cab911a107ae2b381ea93ff322447f49fb8b9212a2372c575058a3522264c5950b56132218ac3150505145e2d185168993132437249f988861f42191ca6712b501ee03d8c44862b0c8c18a84cb167e2a8249fc17b091624fc065814681b316dc2d985770f5203624fbc457097127c63e88a9d0fb927ae6478576939f06ac333411f8136047a434c5cb120d182e076860b15b206cc434442788ae12e4213455b8432156a4e0c77905421cf24d7c45113530bb425b498193820f6c4e944a989521f724b4c907088223ea35dc5c90d7525862e588e2927715343604929848623b2490c4bd17e11c4e5648a9b0e262bda48cc4bd12230db4288457f8afa15fa396c72d0e5523fe23d83e90242326247ec575084923ae137827701d2252230ac61504e9235630a894904e1232615b8d28910701040134667849a199a32ac2470ca9144612385108aff15fc2c088fc84230844107486b81be2fe2434c1ab167d181e24780ed0d6a181c20683e71695111622287f290a70c6c12684ca908b1d7c44d80af11991cbe2e6872e907b14ac16148278a5630b2412c3ed1695135e07a8004866b0cd45994465890e1192200c4d70801203e2df847f07de298423a418b8426083c05c818a8faf34dc37087af8a8e0e023c7c7a901e51e260ef811516091d766ba87d08eab170c39e46118a5a18423a4c9d90882268a28bc4450a2d1006200857684233234108470d9696130c11a47018f9a10dc3ec46f388fe16e2374c015010d047e0b88485023e306223dc3e9195907f60fe80cb08f51b9659f85768dc7257c5268bee899703bc26546db819604aa2bdc2bf0af51b362e589d88d77172c419443b8fe610ec3ee44cb81ce009a064c0c90529095612a8ccc837706ec65043eb87d6132a35cc0cb01e519a61ec8cbb0bb90d065d283e90682257a213c0ed0cd231621a0c467148610b4213834117411a9e0408491028d1a8612381df0d411a8e15187568a23077c28846a186da0f6c08a8b8b08e11a463098264827304e4238468582be313a33bc4390a9919d633a838f071a2b0a33acb3907262b120a5c14b029119be5cf81468cdb08fc106466981da19a20f5c5710aea07aa334c57519d9196e32d87188ccf078c13a46638d661aaa32dc0df0ead19666a48d1b08f119560ef81a48c730a240884637939e11e231ac52f16e918be25e8c088c53))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee127824d0ae615a42ba85ab04621034192850681233624195823080b3043c236805901f609bc0d0823901ba209c5ef813f033e0c542748091030d0c566428a53136602441fd89d113c624f44df88410c1a1a0a0cfc57f0b9617240928c851b0a196449689d9136218ba09fc5ab09820c5428187a8821f11b411c84fb01f60164137813f008206845d685ab0b42067c31c8d2b021e09da0c3c9bd13c210cc4d3410f821e294c04888c5127a27b448981871081067e24985b90a4a25440cf8a028d43169436885e10cb30e7c54e8c848c7309bc0d58bfd09820fc40f6850288db16ac36185a1047203ec02c826f17be039c0208bfd0b5606ac59f82850a0611b426c8d6a8b4308e41ae450385c634da27dc23912b50c566c48151169607f211cc0fb00b21c440a18bfd04de01040d583150d7203cc11c80cf1a9108e602c871102862ff407d826f03560c542d5860f0e9e08e4272c2e708e325441ffc5a110050b9e3d184708473130429282390f5e1bd213cc2e7113107f61ff823081f703ec1c8419f92a21a8425e8533021e173c41a89b7125e09e44e240fb80b220f415b819f09ca1d3c0a1829705aa03ec0fe84710dfa140a0fec47f03fa196423c85670a7513960f1874f107a149437988a0833f050c5fe826d182a03bc2f2831514ee14945e581c9033d0b9e2e8886480b32ff402c827505ce0e461ae8cda8123173c04888be85cf1364379410f8722263202cc271052e0adc13a81a100b22f7c1ae810f05ce1d42087c8070ea2043c0a142e784e209d40d988070dc2353c505804d013618e409484fa821f140c2e7809080b3043c13882b705ce0a5c2d5860f09ca11c402c86fd92a2168639287fd0f261dec3f586fd0ea111c623885c9100911c62bf85a50da21a542e484711a1e1fa41b687c48a8326941b6898689cb16ac3078275035608e45ef87d70dc216f418444718fa21fa43c88c7f0e4508e60f68d36821f16ac3618271056e043c0a1854104ea0a5c0d581b306422cfc2078431047211b2048c88f13b624bc1148090847315fc2d286d10d2a17242e586bb024a0e7c4c589c3125a04545fa410f84ea09c415b84e51922050c2a08bdf18be0a5c2d5804909820c843eb86e10aee103c011836b1a9e15e4218810f025611c440382390b9e223c48489db0b4220d211cc8070ea208e427dc5cf111e26dc49789c50f8620d2238c5a50da21a542e485cb0d760e7c4e184711259025e0d581b309f62cfc19080968e23342c689470f87d2321a384c5ab18651bf612381150fdd1a1621c854d0d0914de29b880683fb07f41c180a301f611da37cc44f008b28fc02246a1926a20ec4dd89cb121e264435088c08deb2f7c29046f18e221bc437e86f50e121be438747df8ba2173c3d04495953e2b2c002446d900e1f1c3fe87df0fd61fd440183db092a11b24a8c9f3132a244c4df88c510822744350893c921b25744b3410587da041247ec8c50a3b1744452437d86fa151c28e48eb8a5214e4290851f00321eba1e4c3cb079123561958cc2914307b43eb489188fe2be2238c3db08e1203e5ff880e837b06f44a844f985b628dc23f8a610c6d11c608a847084d30f8413480e701de13e4643457d8afa1604438c5c912192096652818d103707bc6c7443b8b9210ea402c4a9100d0c56077831486570cac450437986f2052a29bc7fd0a6e202a1bcc08701362e7a0a8c4cd02a20de22a8c09d0aa1152600c802500d20c241f885ad070914e66c3820e881b08c42928ac10a71011613885730ad215bc2ba840d0a9216dc0228538862b2cfc18a462582ba1892379c5af0de5148e125894902a220121bbcb3306ee0e7205fc4cd004a2ccc291854706fa02fa291c2cf166607b42a3837d0a45205e2e587f29013165c51543ef8d820fbc5f7837f0a2a252464348058ae60de44a447f1935611044f2437986f228b2291c4cd0a4510be2e2890686bb172c65b42ab8b861de20d6c42906ba10ba0a1c1430e5200dc60f805300aa0aac5b88275002a006404d809d0aea15a408582e50d82288c21741a791d6069c0d688d48fdf14cc49047db8eea173c3bc47cf8b92213a3e6c4d3184518963128c8b02151c8607180e904d219c653b85768cab195444b45db990e339c41243eb835612fc1f5459b836e1c821f5c59b07d6009a0a1c0af006e307c02980550d3a2dc400a81770285119639e85cf0e7102be0578729056219c423285da87931ee43d583c90f65132e2e48890808b011403482fd09951efe2e7891287970f2c3f983c70f7d1cee6a9873b1a6d1f0e114811515e519362608576827f082c09f43a38c9a0e8c59f47a38b9227023c1cb7305e5132e4a484ca87970f141e587c48a93152420740af815e00dc69782308edf0bbc308400b8016147a389ca1509de29ea2d0c1b70e25010e021878e85c716f42d042858aee130c17140af8d3a02bc3e78729183e00dc6978055056209d45b886671552026c05d80bd08c607d42968a491035083640181258b961fc2057c69d015e168c1428463183e00dc029805516e2199c00a809b017602f40fa8125154608345598d608e9f008c00c80f28e9b16dc258473581ba09a44f546ef8b921cf22fac5c911f109de44c85cf111d02be05782970bea09dc01a8a4b0dde01422fac0af052e17d45f640458086011413b45db983e) (ReplayFast.packedGroup 6 0x299c08040fb81f601240228a670b2e092c2d5847f06ea0fa434c8577097e187207dc04500922e14214824b01f60b2446440fb808a01241258b8508521b0450d8c87056e2d32024c045059e0122073c5c90e7d01264ad816f0092136451e4095845a11c2024c95b008a092c024898309b22b5a024c10f008a053407d816f008201242d5859504ae02543c784e7184902561258b85012a039c26440fb81f601220b7ccef008903ee02280fb19dd0536464804481f701142ca824b0b5612fc0d5857701f614041c840fb994a206c50b40ed929a25941b689588093011415b8b6b035e011415b8b6b049634a4164818f008216ac41284c101da1e3c024857681db256c022824b056e34a41648b6b0082136c0c788250a4a08ec04580dd0bca1d3c1718a7b070210e425b843101da218c13c8751100e08a43e38b3507262af2076c72f0336307436885e10b9227c2022c045104e03b204bc1bf19a9020e2a380a480b309342f14045808a03b42428c2b008a03b402c80830ab60c5c0b74083865601660a681730b56011407684850b722ff407d80970a4a060c13b8315030e1efc0c38c8500b2294c2e789ed010626fa0c3c0591212276c4cf89e1136e020e1eb8082829b01140b98bfd01f6025c07685ab090a16e42928183047217244e085cb0afe26d4483899d13b2277c1eb814c8307165c4ff895e82df011415b831b01da12140c18a05049e165c47f833b068103b6076880701da03ec6c040ed808a1c24076412d8b921d7207dc17318c60112076c173028614040b98143008a03b42968b751442065c0a082eb0c2103b607680fb008a05cc5fe809709c903b607d804502e62ff404b8d7d01da17243ae812c827f172c45e412d8d9a172c4e18907036e0a842928c1d0da21b5c2f0812d02de06840ea40ed808a05cc07d8bfd190a025e0a180ed0c2e123c303844f012d03ee022817317fa10a40a184270b563474292857f0a5a122c0bd80fb030e04fc1498871045e1c041508c1d0da2178434a85c9136227244c783fb05762d12149c5c913d108be2e489a2827f04fc11787770bea12f414985c9113e240c4e081df06da298c60e422f8542343c2e489b1029904fe09f85c9130d04fe09f8d070b9212f44cc899b055222ba0c3c4f717fa10a42d58d1d0a4a14b407d819f045e16ac68e8525091605ec15085c9127224ac4938437183a1b442f08695153a0aec66940fb9aca132c07d857f05ce359c0c3857f0f9e172444a891911090b9e43b884710ae21d443984bd05530db41ed851084cf185c18d86070c16099c200417382e60112127c461020e093a0b9c95b02e60b72127cca710c6243415b823b0faa08a459b419b85521da2077c5ab0335011638881430a0201143888bfd085212a43888045028603bc49884e90b2e16ac1f7824f03ea0b9c2e483fe89d3088c19b44a9902e201a173c1af126e0bac41f424f8e22050c077831f104e01145fe842912621304173823102a206cc4a485da81df1c440a180450b2e16ac25483ef0a02071c5fe80ef049e0cdc0fa849318da30a427484fb0a0627b44f989d1118a244c49e8841036e045457f45038a06173c484450389f6173c4f089db131a27141b680ae89f7224c42d885f112e21ec443865510a2162425e83d90a2113a638885ab008a165c0a1850117fa03bc254824f066e124c61484e58b92049643485810b96049464288bd13b224b44e1891113150fbe00e81ab01de199a19bc59707d21b042a68a13077e35ca127c1430b56149426085b909260fa4643824d049e0b141f78c11036608c2077c14307c2113c19b80ef01ce1f0433844a997fa10a60a184510b2e26bc25b8b4d0c4a10a2238c229114911b60eb836b0dc110ce1f084c11b122354643823104d6099c37c8506881b10c425843918a8a1c4c39d8c80808b011418b871086ef07b45ef8666844f089c1bb851c844f231449e884113e6259c4e881df022a089c581437784521744414891b12ca0ddc4ac422b8476214444b885f102a08ac443837783be0454581432b9a160c5e2808142815f304c3318cf68107091c0db84bd140214cc4034045815e020c022852d035e273c5068692845f1724476418787b221f20a6c4bd045e172436884a91839040615b8936815f02bc02240bf8b922762057cc0d0202287c0d780af056e214a041c0450a5202fc51e80830a5230340d784c1030e08c42838325062e14e40a6894903d203741f8857919b6041c2838197052e1a8205fc083008a02fc17343158a6a24ba173c529030e124c5ba42398b92172c496419f8b9224920c3c1af03f904fe2e488fa81f7172443740bf808a29cc0d784c1046223ac0f480bf0286065c1b184b705e21dba05fc1af0462303405f824f1822141a05fc1af1305020e0418044812310641404083943e06bc05782b7012209ba02cc0591202161c48740598b12162c4dd404580b2093c12685690e22050c5fe8c1101f606cc5a580450a461ac404e808306ed011605f804519b502fe1ae8045817e011402c86e508e102fe3888bfd00b2050c2ba824f049a304414186e505ce011607d805904ce09ac3888bfd049e2d2c0a185ab0ae6149437a80bf0b720dfc09f849306d2011209fc17d1b0503ee1c88059049e03ec388814317fa1b942ba824d18220a0c2b984dd0a561392087c83d12b5)) (q (ReplayFast.packedGroup 6 0x24b206cc52d16ea140424982cf066d0016032817f04620c2c292803500ca00142e488cb104623ec06f85cb120e036407986f311da19a448140d98b9200141188065119604ac41185cb120e23e442c83631a16188444f81a300da26a45574005846204ac1ac8363061600d403285a30b9617240028c8513ce1aec471814d037a2d041ec8afd138500162e485c10b0208c4095835906c61404192830b0a4a13046c4803500ca00140cd80f30a721bcc0eb81e91822036407681bd108603ec4178437187e16920dec0df1976351a076c3d507b226c407689d281b3090c2c089a310f220b45ee8925133606dc07d8115133203641ed86530cae17dc325869b0b4a0a0420c846e833704ac00285c904620d8c280830b0e7600d46858621033606ec409881d1072068c0db89a9161d06ee06f8d470c861a241fe837503670f643f4419b934621e44c388af105a06dc0d1806d155900162e4823106b20d8c192830b0a4a13046c4803500ca168c472881f11b6001407985390de623340eb81e911c2304408a80fb01b2237432986870a7d001646b881f0c42226c03680048257168c283812b0b8217246b889148257168c283803500ca16046b885c90b4626b466588e5088604aa01ac03506b9065e05e821481df0b3c2cb80ee830f172c2e488bc82df16043098c9c806b01940b78321154a0a0c1f3803501e105fe39682a102e70a9c3a9416f98de019468585a3056a015405d82f2829f111429e412b8b8204ac42189150da2037c63c414b84860a740a58260800b03d424d8004829b361414e8c1d0da21aec5ca829d0b46351c642414b972e3072095c5c10b4a245414e88e68237172421e87b8821f172c65a410181a6321a07dc3ed01d903ce507803f029d03b62cb82b3190d036653282c1048e232a04bc5730986131430a40959a3a279a032c5a300c9021e0ac830280cf006c684406580363424022c01b1a19010e00d89e6803f25ac00dc01b19ae011200dc04505ae007c56b84d90036140400f8045049209d456b85250b3214b45e5801b097e07041698ce10b56099c021850b0375010e2318bd48037011416b801b0e12007a00dc04505a6256c00d81ab035e16ac00f80450b320924670848b15ae13542bb80d9008609b403281728087019c660804280cf025c0a5803d06f1006e02282d7008a007c00d852d1a86234200dc0450456007c245801b00cb1a64283401b808a166400f8ad70a4a2f2c6a1823b0b5630cc245824904ea03a4071826f14da0a1c65f880f00361c840138a7700ce0bfc184809d010e12c4218806504f234144b3894d114a03b404a811b157d006e00d84d10aed019e0228599003e2b5c29286b080cb0a5c60e86d10d6617842d587350b9a06f2021ca7707e1007e02282d7003e06bc021401f803e019c02180f3008a0b4c2cc82490b5606cc25f850107d61e3c03280630132027c0bf80fb087e119c55186ea81f7011412485ab0086019c00f81b307d636242cc80f3097e1e3c1698bbd07d220f437f810081e7011412485ab1439010e033801f008a166412485ab143a010c0e78b788087007c022824900ce16ac5de83e907da04ac2808a1d097e350c2cc80f303c6043c02181bf03e613742db8a35052e03ec21884b1087d03ee11d8227183a1b442f085cd0b920a62033c067175603ec033814d03c607120a6c04500ce0a1c13940fb80ce007c02282490b560dcc6114067830e06bc07d814d03c6019c0c380451a8614b40cd819703ea05ba0cdc52d03c6062e0fa818a832f078c0fa81d4829b011400f8d430645019e0c380451a86019c00f8a3501f609a40a6418781f6007c0228599049216ac0c3826d052a1f343fc4187832e0114169819b030e256a0cdc01f008a0b4c116419781f6007c02285990b5610cc08740fb833601146a280fb045e065c4ad824f891212c20cbc045003e35144ad8b9306ee0a243a1842d032e284c49d422f808a007c6a2822d845a256a080c0450b561bc43868101046908b6228850682030eec16d812881f703cc00f8045049216ac3e640f3808a351447a401f808a0b5c07d80450b3209242d5801f01e60404020826d0f1e1fe42758c948457350c4ad41bf8a5606fa113c2270455073e29681bf897e010c26e40f3803e03ec0228599049216ac080804104da03cc3fc80cf033105be109807d047d040608080fb003e1d3c0b78a0d006a307c295831f009a02740e7416f8202011407d801f0e9e166412485ab051e2d943264101820203ec00f81e302de07d40df41d58a5a083a0dfc52d031505be02280fb029b16642d5810f8982010c118410181f635bc0228d43003e16640b780cf141206fc087823b02020532087c0cb04761184448810e837f01142cc80fb02de16ac26087a882df03ec00f803501e5043e0878d0b044d019e0338063013219b200fc04505a6256c24384b1008a0b4c4ad85ab008a092407d8403177a05ba00dc01b003e0fca0a6cab30299066e022824916f1065e1ba8571060e1d3429041878d0a12da0c1cd89010505ce2b88249038a09520b7c4570a0d053645188fc821f1cbc11541018f36174440240fb808a351438840498fd60db43e34045808a0b3c15b8b85009204042d580fb01c6165c1258983169a0a1207dc04501f63362080c0451a520b3c15b40fb81f601240228b850852) (ReplayFast.packedGroup 6 0x7b400582910a962e8c24c816f04661e244ea41bd82e60a5c51a401f8192007a0d9c1af146903260b982970191066e0b98249052e09c2064c59304922e4c06481ab146906660cd8199050506a62a68c92833f12541a7827e81db15c42b584c30b3e094c0768026833714b426281a909b906662b88c77167d030619380c082e705cc2d182a505a62e6c0b9c173033616640de8297054a16a422e83b5033e06cc1e381988367066c41e817283331ccc0cc8758833706f40d9819a837b0b4c0de8d0883831cc439983c70e7906fe46c8923132222ac4c98245124102263a887c701ea0ee4044850f0e49002e260800a833f067c39841bd855e312414b82af18a20bca0ddccb30e4d06ce2e183b4833f1a8c3cb419985461e620b9c19905a605ca0cdc7410f3a1d920ccc21f0b86173c3fb4187975633320b9c3cf0e721e84151875a819307140648ccc82df25042e1893c82d31164157414f8e4e170c24d41478102149c24885590c5204745d3814703d2032c11f8c070d6e0e920a2c0f7074903964258c4d028901960728065173d052e404833482830914494413f9af20a9c377413d81f6042a095c32707450496266837c823f02c41974035888600d2084cc21096d03f62d68529159d03ce6c5830881df172424d40ed82120662039c0ad00e500160028d0a80cb1ba403240e582f6122c60c40798f5213c2002c00500db0b4c686406582f6122c49f866e800b01940bf80050b921de2002c00500da35f2002c079000a10c406cc4b91a1501e6002848b01b214b468585b900f2049206cc5c901ca001406c8d0b0b0216943688b9500da019442a8895194605ec315848b028a044c42789cd059e2172072c5c901da001407280d91a1605ec2c085a50da201943b085c10d2a2e5424589f513a6265c60080dd089a05144c08cae81db16042d286d10b920014685817b172a01b4032885501da047c17240ed99463012072c00501b2342c0bd85810b4a1b4434a85e1091603942e485a317ba170411984f501de274a072c0650b02169406c80051a1605ec095848b0da2172431588450c562e5460080dd028a044c0f0825081b3149468f800480ff0d8c258406d800a01fc06c806d091e036c566843a81b717240a7406d81b20014685807f00da036c2968079024a163a060c48f0182039460b40db82de061a06cc0051a1601fc03285a313ee0ad4637884c80ff172407980ed00fe10c40028d0b00da090c2d184b90a2e2d042808c850b0211044ef89c313b20f640db84bd140214c436084c680ff172400280f31a160364296806d01da01e42c085a50d9e191c0928d1d0da21784121813f04422dd40a5830b018215c42b984c50d262ff409e814100fe03f406d414b8b46172c64283f9138504fe1678220824b15ac52280c081e703640028d21025a03b400280d90a5a13041188169048201b42e485810b4a1b442f0862b03ae0c2c36f892b07f22492076c0d91452001203fc52d098a29dc03f869281b3172407980d901da05cc03685a3027e04940b785010a2d0366079800501da342c036814b01b205ba0a5c17b091610342c085a50da2178434a85c9029503ce076806d000a03cc0cd816f086217042e487f1144a2d020cdc18701e700140798d0a82e700146858cb901b2342c167806d02de231a0a5c8c3115222bc07788b6825732e40bd848b05b103b6002809104620c2c036812b025a03b2095c525144d03b62c085a502de1b442f080ed0b9e22bc1fc88b681db22cc45640918a4a347a036c00500ca168c036848f012214b45ba88e4812301940368cdd000a123c68580650b4605ec15a884d047a02e449f81470b8223a416780f31a4d01b60328cdd00ca01b43af80051a16160404880d9886212e2048c5a50da21a542f0800502f6122c03280f301b203b4077809081e705ec25a40ef99a60aec5c640ed8b92238206cc5c911ad01b629285ad000a01940368a390123172446d406d8b5a14940028d1d00ca01b42208cc680db019400285ad0a4a3474118830b0b02169436885e107f2289c47085cf11bd001600280650e5a01b4002806502e501b6002829d00ca0a84395403581be2fec2af85a4800b17243bc80350b92001468580650b46036443c88db130e2f74642806d0a5a1bcc4cd85410122268c28089f90936052a048c243134a16040db84bd01da26641ed80910bb233f2076c2cf0d82067c29881b881230f6c36286970c920242036c82d134a22bc64e806d03461904319820303be0b3c49240d980ca17243b080050b92200468580050b92036439185c101da16046a386450db2169421880df0c861a2454e863b1712090c077850101e604ac0cd86c109620b442db81bb0ae223ba0cdc881116226c44dc81a3029b12f4364412b93de274c25e83d90ac103ce218837481df110c21885a312e2332c1ba897f059e0f645a28115123d03b62c08d470c8a1b642d2844301da27d4077898481db16046a386450db21694221852d0de603b431d85a30a0e03bc4f78a3113a503be29686f31a8e191412180ef018212ec0d9856081df14b4379830b064a06f429c83d501de26c2076c4bf0a0203044bf830b07b206f206cc5c9000a00d468580650d7625842d18d4701be172c32086430b822794446898b13be18cc344814d0cb231ec06c88bd00da068c10181df059e))) (q (q (ReplayFast.packedGroup 6 0x19e433f85e90c36000c0b68071000200b402e8b0f14162c841128074800701bc56f80bb161a000c04d812f026600a201dc39300762c8a037cb2b01762c3425583ad000e029c0158137012e2c8c01d8d0100e100ee001809d07160e3c37b8b26800711a403980811602000c55b813300dd000e001857508d2020423b84830b6e315c23e8b0100e604bc04c80b7161a04c456f80cd007635bc07c826b04962524126837f03150206039812f058a000a039c06f016a2adc59583ad0006001c053809b0956054c0498af5012e2c8c039849d0d4a0202039cb2b013a105420e841900e62c9204bc3931a021b72049c0d30519020630f816a808f0ea45934029831a2c02004c415067d000e0018b2b095601ba001cb2b00062c9405a8ab700de011c02d804b075a001c053809d02a6002402e85f10cf218b41e6838b071e0e4c05e8b27164602045904009808e0eb400380bd1642085c58f80090cfa19ec31386730bd200a459382f9071e34e40e1836f083a2c042348af5058e0c3a014c0a70a32024c0558b0f031e2df406a81f7058e00a403a409387160e4c25182fd1645002600380a7013a0f341c5838f00122c9a023cb2d0126016c02580070436155c08f806e801315742518c5d09da1522001c07d1656000c0048b27075a025c2f68681008e024a04bcb2b000600245938301013202f405d8b21161a086c10b8b2d163e128c28c838b16ee02ac0548483161e2b7c57c818f110500a60998b0080130eb4014867b0ce617a40048093817a2c82004c21b042e2cb458f80b5156e002462a86dd08d211ac0978405160100a600380a7079a0e3c1c68ab7164602e4590821b0051000e001807d816a2ada023c007014e0f341c58b4f000e0f4c59684ef0aba353c387855080072cac1d68007014e027402d800315ea011c0ac85ef0bf219e435283cd07160e4c1c78b23164e2d3c234849d082a1064039c3571651000e001806f81762c32014c029165900260148b228007016c59583ad000e002420a806f0cba01740008003017a2c8403e8b27071e01cc1b881f703fe07ec2848b0f16fa2c7a03ec361142901be00380a70cf20f341c9838f16462c9c1ad8a1480132cac0a9805b075a001c053806f0bde277433c8469079a0e2c1c7800880df059c00383610e061c1420f84b6800f027452b834d000e2ca41aa835316462c9405e80b501760bec0148b21156e2c341a18b2d0aae12b420a821b165601f40a98b6d00de10840238af480fb001c5948355164600e41a98b2505f6027451984f300520302037c3ad00b6029c24b89dd07160e3c2348009969e2c9a003c093069a02740378029000e13bc591841517422cac05e80b501762c9c33a8b21156e2c3403e85e70cba1a7c14580090a1216ec2a9406f81260d3404e8b2d1656025c5918357083e2bd4023815900dd030604d809904b2094c286406f875e029c05e80b501762c8455b8b0d0436016c406806e812f2cac1d780a7017a02d405d8b21156e2c342ab839300fa12ac1e84093869a2c941a78d2f1645020617e84a307062c7c28484db03ca2c3a037c03900fa0e2c1c78b2705fa01bc196840715bd01f60558603161d01be03784db161d01362da852d009a01f426d8209074901f62b7856b0ac615b429681d3063e1ad2026c56b06520164296804d04262ee4523883e809b16d429684db074a15ac194807d0099016602c8ba70d4e032c1708a291a4d0166010894f0ab100864a7805901261244040811d0182008404b40598126124431a805901af14140a14097974e1a9c0658081092214b40a240218a5a16e4178856d0ac615ac2b78a110ca209bc0e9802101ee0522049c06901250166040852d035e251c06b86110c52025c26e80e9063e0c640a18507004e051c2ac89fd047e079c02c81950a9e045c6038c7d0b3a2aec0f541d799ca18ec5c4864f14be11b453241d580161dea0e9c4dd0b6615da07fc4b1091612dc07f8b5a838b196c3d641bd802e28ba0bbc177014906e600c85ab0b622ebc02841b38366050c3ab8cf500161daa0d9cbd7001607c443041838306233c0a181c51285060e0e2894312fa060c16988f2830725e40c188a7037a06cc0e98974830725e40d98975030625dc25e81d5123a06f429981b910cd060e0e2894312fa075416a852d123a090c0de81b312ea219c56a8649172a18ac12f86df0342075c69b820f046e060a0eac1c512860b3c4be41d390ce073e11481b703a632720e2c5d112f106ae11481aa837b219c005829b11e506ce4bc84ff0b9225ea0d5c1a3138d05ce0b9857683371df42e287748323043455d810a82e7064412d416f99ee1aa460040ed8bfe199420e83b71b223102071c623032503262e187dc812b35046a4404382860adc27f8042808b166c38b4043806e307c021814316e20b7a021cc1f1a5e050c15b8037028608c45b882dd014606a200fc349068e0274568400b97fa05cc00582970492010c138400b803e002c0b98297097e08d451a401f852e05cc5c9801f008728d402081db0099007e14b8173001606f45c98041035603b411a400b801605cc27f801b0b8e002c18b8172801705cc0058297146a136414b8a3504922e4c07181870b2616642b18094801705cc06480450016007c0b9400b81920a5c0b981bd033613640d981ab0036010c37982cb0db6) (ReplayFast.packedGroup 6 0xb5c2cc800b002a11fc2d783bf0096151c21c8a4108f211d40908463022604ec2ba807f073a0ae40c38675185200140df4057809e28dc16b82db17fe11fc2d780570a8e29bc289863680af013c23f837505ae13e422e8916809f005423f804f08f211d40ad856705ba16fc5da81230dc219da027c015009e324c388404f88fe16bc535401597fe015c25a80a3059e11fc0bd86370a7612c42b38095002a0da40274057984212d2025c3bf063900fe01f845b08ae336a024c26504c6002c121877a808f002c4e0403f8b96172422b87f2807714ac5ba4039807235ec29587610b56173c5a3875a80731d843ac85c90ec614141e387568067114c4d48b0a80630c842438aa508ae010402d402f8f621edc1b687aa805b0124401402b8f8e35543924029822a075a008c3b909ad003e005817f0ec60c143bd400d8b4607f4002400982be0602001c48900090006000807100020d8402e8adf16460034593838d00062ca41fb8355001225b434e839c80132c8c0068b2700062ca41aa805d071a2a9c27e806f12dd00060078001161a04bc0048837156d003e0038001161a2d8c0078001161a001c592800d164e017456f8a57094a004455b8009015a0e3c5a98135069a2c0401480388023293c01d83990735003e20a8001161a281c003cb2515ea003c003805d15be2bd4061800d164e2c9417c83b1009600045868061005a34e401786010ce617a41a5837108d21424595846b160200c4097813b156e00ac03b801103ee06140ee81ef163d00c60008b0d02b60d342398126805f2c9457a805d15be030c054402d80ba2b7c06180ab0cd5003e20e8b2a800f2bd41c5800d164e0004586838f071a2adc591803f05de0ba40978b0102aa017456f80c3001a2c9c00386010c1204642358b2a800f017456f80c301522c92000c001005e1a7455b4001965612ac058800d164e0ecc02e8adf069a00045928007164600c417b838d079a19f41af8661160e2ca2003c07500030d340178ab7165612ac0588153001a2c9c00082f9000e2c8c1b18b29082e0ccc33586270c3619f40078604800f003459382f9165612ac05883b3071a0f3433e80070c4e0cca003cb2b082e001a007c12f008e2952006c00300ba01ac55b8033001e00b4591839506b60032016c057025e00b45808b2b02ae017456f80c500d62adc59481cd00bd015e007806b156e00cc595802d16022ca402e8adf000202141ca8aa716460d5425383f700ae111c22584150832168c0398af519fe2d8c0988b0c80af017456f80c50d1e17ec365813100bd003e0358ab700662cac594805d15be00045928417001e02141c5839516460cfc32f8b08801f2cac5948b25082e017456f802d160203140358ab7025e0204591800f00ae01f202fc837161900b6595806b156e2ca41b5805d15be129c02f808702762c340a980b102d6186430f8a190d0234fc57a8161011a2c8c02b86ad005a01a400080a4811b02c4253815302d6187c340806906d600041aa86ad005a0292043c05f00d62adc59484a700ba2b7c5278395072e2c8c55383f7096220aa02fc06b156e2ca425383ad00ba2b7c0978a4f07160e54591803107ee0d5402f83cd0cfa1984189405f965201ac55b812f06d6293c1ca8b2306aa017456f80310716076425383ad0226023c04680b101662c34590805f040e082c57a8b1f161e10640c4808707ba04e2035c06b005e2c32035c06b00e22c8c1de8b2900ba2b7c0048393025e04d4580805f15ea2cac20c809680e300046cd406b96522c941a9806a80732ca402e8adf000205740288015007204345918b5906a101ae5928b2900ba2b7c004812f026a2c0402f8af51656129c20d83ab02b203b4049868d0b82112202fc15b16c603446b484b0805f017456f8137001100b659383bf0aaa2cb2006c2fd171e2d3a004c02f00ba2b7c015806b16461b742f586270bfa00341a6834f06aa2c94594805f00122854070839d07ea01cc1e5400d9646017456f802b00e22ca400683f5005a2c941af805f00e6117a016c6dd0bd619841c982f50621002602e8adf0186031457a8b0112aa34b40048b24801b1b742f585fd015a00ac016800d01c101c636e85eb0bfa02b41fb86cb001a00b202fc0ad00ba2b7c015835f083e2cac57a805f018618042f485fb0dba01c40708b2307160fd401c86d480bf017456f8415083e1abc57a400f816a000402e80a7007e0e5417e85050a022ca40348a55033a069c59584a7075a02dc02f8b4f084613045968d3709c21f9c007800501f614da05bcb2b082a017456f846908f604840438a7703222bd205ac395007e0bf45d88363079102ae5b780a998822caa053c39514aa2d445ce4057869a000402b409780ba2b7c000815919be180428d85e901522c32049c0c3083a30e462040818672338c36540738002366c001805d15be020457a8b2316520fdc03987c88103281c2598b0d16462ca402e8adf07ee017456f8d2d0e3604c4580407d86ce060a023c38b072a011c1e6407586b22c92039c419165501be2538b2a80bb0004534405b81ea03c4067840a8077293c5ae81d8805f0004522402d872600ba014c001148a2c8c696841512aa0da43018c49164a1a745878b21156e07fc25040079652000e1b48055000301f459580bb161a12ac1d68007014e016c01d83cd0cf6)) (q (ReplayFast.packedGroup 6 0x168c4a28059020d022e00d85cb19ba2bc43e5403b800a120c01d40898b56022436180048113327c2408c2b003616ac26c84db1472358c2ef4085821e009600d80251839020e028805c810308440fa8017010a024a03ac0510d8d0106020801b0b5632aa038c039093e08e2036cba914b20fca033c06d1a1501862958b1680af037c1ef826280a3014401c80570542001c06b809700e1015e02b81d5008f1724023405780e2006c005805700c2245403a801d08ba10ba030c08100e1015e00580710036019c005805100ae06cc00e845d0b86173c03040678ba2170c4784051854e014202bc08300ce16ec02b8d7a81070d34040c14300ce002c2e1807480cf002c0338071827e014401c406780361df2030c0390036242a028c0510016015c03081b30b560a6c3bc8067078e183c3b6406780161f6a030c29700ae2d6c14d800b08ba1f6a02bc29b00161df414d800b0555014614d81d480971fb400d8039003a1fb427f82d30fca1cdc3b981c900c201c2024c459003900ae01587e8804b172c3688b95004900b6005829d120500ae01585c9000d00ae2e887b10f3e007422e85cf0fc500a616a82371b12020c2f985650b7d009601c82cd0101008e0a0808e8023172c05f400799b600a40338049014e02a4048802d000e1d440158023077203d40448011013a022c05c8385002e2b9c56d81ef03f22b92011c807014e1f1c0118aa5078e00ba011c48700ce024405380290152008c003802b0ea200b402480391ade2ac40d1873e800f0124373804b000d008e1c38025004600641f28c688097121c2968057185215ac63b8050800f02443f580a90e4a019c01c83b9001e012c05280068153341463187a6814f20f46844091802a3422024c8070092024431d864f014e201c03380a90a5a170c40585e515ae0ee2054c0670072091401488031a621d42048c1a100ce00e40488007001e0972048c04909b216c40338c271a3a121c1dc40498342019c01c80910c7e0122048c067012214b400780a50152001a026c04d0c1d02a603380390de61fac403804b0b861c9456b880a8123201c04880a7800e34143d385c31a0502463a886310052200c40381a1040208a439f4029997a1fd401480910a4a16b4033860f0b7200ac3108487002100a60488725014a001c29280670072003c07e86f30fa600a43f54091900e02446c040a59a0a1e9c1678d08807f00fc063409b8b921d842bd8690812f006c2e34095807217740034093916a0852046c0250a52133c0f4808c811f097c3b0408d8a3e0f0429040518d3a065c028408184be00e203fc2d30a0a256a039c809166501661f482d312ae1b0457e82cf1486059419d833d0dc62f9408583830a2a040200ec505005e016400e83ca80b326a4039401d80e60ac401c824f0a0a023c040808d00b2017400e841500e60ac4157827d006e31bc27f809315ba35fc0e881c5066206dc58e807f1621024e0d1871515d2072c0758ae0811f023c2828036811f14bc0398a0d05d60852046c05900e60ac404080f4810f175c003405980e60ac402c8087037a04ac0208408810f12341938412810330cc282808680b330cc2b68d6c803f013c3c5401d80ba13fc282801d003e10b42c88073020a109200fc05500a602746cb401d80e60ac414b82af0fb200e43b88589036e007403980590e3a0ac401c818301ba037c3e48d2f0d3a015400f840f013602ec1f1819e80b313fc02c80810ff6160c15781788103016427f87d880b3141404080590a5a021c68e83c88103023404082af011d023628284df012a024c619849101190256282856d1866024e25c83c8811f1f743b8805b0e95023603982af0372158c17680e50855021e2da8916810301cc158803880e701cc06b803880fb06dc14d800080e701cc03e82af0ef101f60398b5b055e0af2039c2af0a8601cc03e407f868e00940e3407d8a862d6c3ff85430b861fea039c05d00bf06dc14d81c90001010e0188c1d0da22e541328d788063343421d811b13f6006c218805f01b200c200dc01b0a0a006c03982ad008501de3f485d10f3d01d63bc829f0f4901ce00d85050e5101c60db85a7000101be0af8c73027a10b200ec2430d7d004e00e8013036901ae664838280670c3401740078f2201ac3c985d10b86173c3bf87950f161414019802f02861e1c01c806f0f0a10d427f82d30a0a00bc3c3878d0662138c02e87670222072403081b7000e169c597406f807201ac3c987910ba2170c2e7877f0f2a1e2c2d58487185205a43a2876709fe017402d878c80d717243c8406185360172017cd570f761ee42e185d10f7a1e5c27f81430f6a00e402e802f0e8e016c169876a805f1ee42e88797005e1edc2e787b301221c640a180390b861ef400a87b103660b3c07e878100521eb2017c0610ed601743dc802f0e8e35642e88797028600e402d84ff0f6901863dc85c30ba21ef41698796805f1ee410e802f05a6345a017c76b0a5a35643dc805d0a12170c2e787bd0f660054161802f09fe02bc3da405f8812001202ec73d01ce14140e084650eaa20f43a0405b8536073a02bc3210331013e06f804a806b00d43e5404b822a175a00ac0150b5e183a00acbff002a08646b886ab02c6029405d84b4802b12d40278bff002a29bc16b86f30a4a13e200ac04f00ae006c51b853106ea) (q (ReplayFast.packedGroup 6 0x42001c02b0036000c00580050046003400487d0801b006c01c82cf001a0b4c0a0400d800e00e400b80df001a008400e843110d6098418586430d122e34009852b03b20e92002c01b006e001c01c8017003600244c380df000a000c010803d01ea2b4a006c003001a00ac005400d800e006c00b8009059e00e400e8431001a018c034809f01421c2c38386fb006200ec122802e801b001c00d858d00720b4c16a8025006a001447c82f30e7a34940068cc917a60f0c4c74025800e009c00d8039059e0b4c0a08025003a10c45c6868b0c8a00dc1304027804a006c00b8009059e00e44928987006a1cf408a80510bad009600d8009004200f424d402380a2006c39e4017802e006e2e78002802f00843914003800e0054010871f0056001c00480150f9600e406f801d0862005c02882cf0f163394321868907f60f54081830b009e000c01984ff04620b4c0118bab11ee01f44c44017800e000c00a8009059e1e2c01c80210f960074218881101be020c027810319ca190c34483fb07ae21fc00b8025006621b2001c01b004e020c0014027800e005401088108037001c00a802100a2000c27f82d3039220840004003800e009c00a8009059e1e2c01c87cb003a10c406f804f19ca00d4321868907f60b4c1ea85d70036044c0014027800e0054004803900421f2c27f8029103222f445d88491172037c01382d3113900a60038015059e00e427f8bcb0052277c4eb888b00b60b4c4824029800e005400482cf0f1600e401087cb007a077c01488330e7a037c02881a315c609ec5894029800e077c12280150052222429984bd03490086003800518c600ac01083c8805714140034021800e0bcc01c8021007e007c65c8043022608f404180410055010e1798021170608f2020c0dd010d00fe2488916807300e401ec0d7000d00462e780108013001c00e8c490b4e00f4024800905e500f6003801d08b6123c48b403b8a5e254c692894a806f014439e4035802618d2015c09d013200ac03d40318a5e004c1d0402f8342015a015c17102ed003e007801f000d003e015814318c6003c00a814e8057012400340238056004c011402d869e00ba001c47d000500ae1bd8002805301440d5402780a205ba00dc58d003616ac079806a80170f1401740078016001a012c2230005008e23a8002803f117400e401788aa007200ac0ff06ca03fc22e8055006e027427f82310351002e0058d0c8027120c001c077002a001c0018012802b1fa42e1804a802717043f640118f962bc401c400f81de0ee2006c4df00bd002e0018d0a800b314400e40038b46002c001800d1ae2141a001c067000a30ac1ae82cf0026000a005c2d3059e002c018800518560d7401680028017002c006835d08a212da006c0050b560d742c2804d0a5a05f416982cf17b60202005c00518560d7400181b1090e16ac2c2804d0a5a005400d8d89059e0b4c00684af02ea05f4005812900e603d40888a5101162cca006c2d30b46006c15a800518560d7400182f3046e0814014400b9b120d745158108800b0b4c00282cf107a005400587090036010c00680710baa003c1a6802b027e006c2d185cb0d76321400f8cdc801f0014167800b002a010c00680710baa006c002883d0e1200d2006c005107a1c2400d89330da61e0a005c2d3059e002c6b8800c801735c42be801b027e010c0028d89001616ac00a800f01c6052c00d8d710342337400d85c90e7a008c0a086450c7a1b6460e874900ea25a2007c00b098235c400280430b56005c384801b0b46141c6af803e801700146c4800b001e123459f803d00c1003e2608043002a01b426080050e12006c2d580430a5601e40058d71038e06840a8801518da36240a583ed004e00f400885a3056a003c000812d08ca2b1c02240118b46006c218800f0049002e2608043003616ac52d8576800b002c0088a6700620b3c1698005005b068402380888023002c00a82cf05a600140d080430b5600b404e80a317a60194008801300de12bc35e402d80162ff4610800b059e0b4c00280138342006c25b8431027e0222008c01b057e00b2005c01500260b3c0028bdf00362ea43eb81a1001600ec046834d0056140400883d90b961f2a009c2cf000a006c0d080430016021400d8a59002616ac218803107c2064c0208831081d002e00282cf0342002c02c807f01b501b600d8a590b5601b2046c94500b1004600281a10b4633741068d85029a0042036c0e300da234a021c08d008500b601885c90ec20504048808f005a0a7402b88fa81231d84018809b093e0e9a046cc630119010e0488005034202342cb85670036024c24384db082203740238042812702442cb85a30036003c00281a1003600c4077809a812316ac307808c811f1d8414e8822811b0b3c0468595001a2f7c2de8d36811b166400d810f003600542cb85950b3200c42bc85a50d9e168c2e585c919ba08346c28011073e1bb44e1408b811a049401340898036307436885c9172a008a038c01b0b5603cc1c4402380461d8201acd850b96172466e86bb053a00d43dc405980360afc038403b8036043a00ac03b002a136451340158076022400a85a300b2118423383e9059e0b4c2cb801b0b56134c0b981ac80b3006c04480f50b460164045813f15de019c15a408b811200540454059802a) (ReplayFast.packedGroup 3 0x6001c00087f30ba60012003c015000d000600087de800b00043d240038b8e0006003801d0b4e008401e80090002001424d400180ba001c007801107ae00f4041800b0006008401c801d086200341fd868b0c8a025416581c9000201146a3819a801b001c01e80830042002407a800b00190046003803d0106008400480f500160044006c01f0019004600480031341003e00385050006003c06487e0801f001c01e80090006008400e84530376008401e800901ea020c005800d9a5e01540298aeb013a0064016834515d9002e27f8006800b008401e8009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19628 : (runProg 6 (evenMask 217) (s19628,get4 s19628 0) p19628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h40 h64 h68 h76 h84 h87 h94 h95 h104 h111 h114 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s19628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6044,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2164,Z3424⟩,⟨⟨Z293,(R (R Z5162 u84 84) u120 120),Z293,Z293⟩,⟨Z1365,Z6885,Z1365,Z1365⟩,(R u126 Z2380 126),Z3696⟩,⟨⟨(R Z515 u12 12),Z5479,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1698 65),Z7322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 (R u114 Z2695 114) 116),Z4464⟩,⟨⟨(R Z806 u76 76),(R Z5690 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,Z1919,(R u57 Z3022 57),(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4959,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),Z6184,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2230,Z3489⟩,⟨⟨(R u71 Z326 71),Z5237,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1403,Z6925,Z1403,Z1403⟩,Z2426,Z3754⟩,⟨⟨Z632,(R Z5539 u120 120),Z632,Z632⟩,⟨(R u114 Z1752 114),Z7578,(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2770,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z864,Z5773,Z864,Z864⟩,(R Z1974 u104 104),Z3069,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5054 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z6300,Z1235,Z1235⟩,Z2254,Z3568⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),Z6988,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 (R u114 Z2538 114) 121),Z3830⟩,⟨⟨Z696,Z5586,Z696,Z696⟩,Z1805,Z2849,(R (R (R Z4767 u12 12) u76 76) u84 84)⟩,⟨⟨Z958,(R Z5815 u120 120),Z958,Z958⟩,(R u71 Z2022 71),(R u64 (R u62 Z3265 62) 64),(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5115 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6452,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2291 u76 76),Z3635⟩,⟨⟨(R Z462 u12 12),(R Z5394 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u95 (R Z1603 u87 87) 95),Z7103,(R u95 (R Z1603 u87 87) 95),(R u95 (R Z1603 u87 87) 95)⟩,Z2632,Z3881⟩,⟨⟨(R u71 Z742 71),(R Z5644 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 (R u68 Z1854 68) 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨Z1038,Z5848,Z1038,Z1038⟩,(R u121 Z2112 121),Z3326,(R (R Z4875 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z6060,Z1108,Z1108⟩,Z2180,Z3441⟩,⟨⟨Z297,(R Z5173 u84 84),Z297,Z297⟩,⟨(R u95 Z1373 95),Z6889,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨Z535,Z5492,Z535,Z535⟩,⟨(R u65 Z1704 65),(R Z7350 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2719,Z4548⟩,⟨⟨(R u1 Z817 1),Z5733,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1923,(R u57 Z3033 57),(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4989,Z35,Z35⟩,⟨Z1195,Z6232,Z1195,Z1195⟩,(R Z2238 u111 111),Z3506⟩,⟨⟨(R u7 Z336 7),(R Z5265 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1412,Z6939,Z1412,Z1412⟩,(R u64 (R u40 Z2462 40) 64),Z3784⟩,⟨⟨Z649,Z5562,Z649,Z649⟩,⟨(R u114 Z1757 114),Z7593,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 Z2807 126),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R u114 Z897 114),(R Z5786 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u40 (R u7 Z1981 7) 40),(R (R Z3120 u122 122) u128 128),(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1265 121),(R Z6340 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2267 u12 12),Z3574⟩,⟨⟨(R u65 Z415 65),Z5312,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u94 94),Z7055,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 Z2547 121),Z3840⟩,⟨⟨(R Z703 u94 94),Z5601,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1816 u67 67),Z2868,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5829 u120 120),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u40 Z2044 40),(R u64 (R u62 Z3275 62) 64),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5131 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1317,Z6492,Z1317,Z1317⟩,Z2295,Z3645⟩,⟨⟨Z483,Z5417,Z483,Z483⟩,⟨Z1623,Z7124,Z1623,Z1623⟩,(R u116 Z2642 116),Z4068⟩,⟨⟨(R Z779 u12 12),(R Z5651 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u116 (R u68 Z1864 68) 116),(R u121 Z2957 121),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1056,(R Z5863 u120 120),Z1056,Z1056⟩,(R u121 Z2121 121),Z3373,(R (R (R Z4880 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4914 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),Z6100,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2187 u122 122),Z3449⟩,⟨⟨(R u7 Z305 7),(R (R Z5184 u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 Z1385 95),Z6894,(R u95 Z1385 95),(R u95 Z1385 95)⟩,(R u126 Z2394 126),Z3732⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5503 u120 120),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1735 u50 50),Z7497,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R Z2744 u54 54) u61 61),Z4716⟩,⟨⟨(R u65 Z845 65),Z5745,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1931,(R u121 Z3047 121),(R (R (R Z4823 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5037,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,Z6248,Z1205,Z1205⟩,Z2242,Z3530⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5282 u120 120),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1433,Z6953,Z1433,Z1433⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3801⟩,⟨⟨Z653,Z5577,Z653,Z653⟩,⟨Z1773,Z7635,Z1773,Z1773⟩,Z2825,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R u114 Z909 114),(R Z5793 u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3157 121) 126),(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5071 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u121 Z1274 121),Z6380,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2273,Z3591⟩,⟨⟨(R u65 Z424 65),Z5356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1585 95),Z7069,(R u95 Z1585 95),(R u95 Z1585 95)⟩,(R u116 (R u114 Z2587 114) 116),Z3859⟩,⟨⟨(R u7 Z710 7),Z5613,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1820,(R (R Z2876 u87 87) u120 120),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z981,(R Z5835 u120 120),Z981,Z981⟩,(R u40 Z2054 40),(R u64 (R u62 Z3279 62) 64),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5146 u84 84),Z269,Z269⟩,⟨(R (R Z1337 u94 94) u122 122),Z6568,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R Z2320 u46 46) u61 61),Z3661⟩,⟨⟨(R Z487 u76 76),Z5442,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1649,(R Z7134 u111 111),Z1649,Z1649⟩,(R u116 Z2646 116),Z4116⟩,⟨⟨Z787,(R Z5660 u120 120),Z787,Z787⟩,Z1894,(R u121 Z2961 121),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z1073 u87 87),Z5868,(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R u121 Z2128 121),Z3384,(R (R Z4885 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4930,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),Z6168,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2196,Z3471⟩,⟨⟨(R u71 Z318 71),(R (R Z5190 u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1395,Z6900,Z1395,Z1395⟩,Z2407,Z3738⟩,⟨⟨Z621,(R Z5518 u120 120),Z621,Z621⟩,⟨(R u114 Z1744 114),Z7514,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2761,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5758 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1968,(R u121 Z3057 121),(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5048 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6272,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2247,Z3550⟩,⟨⟨(R u71 Z363 71),Z5293,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6976,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R (R Z2506 u104 104) u128 128),Z3809⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5581 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1791,Z7742,Z1791,Z1791⟩,Z2834,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨Z938,(R Z5808 u120 120),Z938,Z938⟩,(R u7 Z1996 7),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R (R Z4846 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5099 u84 84) u120 120),Z194,Z194⟩,⟨(R u121 Z1280 121),Z6424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2280,Z3596⟩,⟨⟨(R u65 Z431 65),Z5371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1595 95),Z7078,(R u95 Z1595 95),(R u95 Z1595 95)⟩,(R u116 (R u114 Z2599 114) 116),Z3864⟩,⟨⟨(R u7 Z723 7),Z5630,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u116 Z1847 116),(R u57 Z2939 57),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z1025,(R Z5844 u120 120),Z1025,Z1025⟩,(R u57 Z2089 57),Z3319,(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z5154 u84 84) u120 120),Z287,Z287⟩,⟨Z1341,Z6672,Z1341,Z1341⟩,(R Z2345 u111 111),Z3689⟩,⟨⟨Z491,(R Z5461 u120 120),Z491,Z491⟩,⟨(R u1 Z1672 1),Z7299,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,Z4408⟩,⟨⟨Z799,(R Z5677 u120 120),Z799,Z799⟩,Z1903,Z3018,(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨Z1077,(R Z5872 u120 120),Z1077,Z1077⟩,(R (R Z2157 u46 46) u58 58),Z3390,(R (R Z4894 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4899 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6048,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2166,Z3425⟩,⟨⟨Z294,(R Z5168 u84 84),Z294,Z294⟩,⟨Z1369,Z6886,Z1369,Z1369⟩,(R u126 Z2382 126),Z3707⟩,⟨⟨(R Z517 u12 12),(R Z5485 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1700 65),Z7332,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2700 116),Z4477⟩,⟨⟨(R Z809 u76 76),(R Z5699 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1920,(R u57 Z3030 57),(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4963 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,Z6188,Z1182,Z1182⟩,Z2235,Z3501⟩,⟨⟨(R u71 Z331 71),(R Z5244 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1405,Z6928,Z1405,Z1405⟩,Z2427,Z3756⟩,⟨⟨Z635,Z5540,Z635,Z635⟩,⟨Z1753,Z7589,Z1753,Z1753⟩,Z2771,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨Z875,(R Z5780 u120 120),Z875,Z875⟩,Z1975,Z3071,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5055 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z6304,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2256,Z3569⟩,⟨⟨(R u1 Z389 1),(R Z5307 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1484 95),Z6993,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u121 (R u114 Z2541 114) 121),Z3833⟩,⟨⟨(R Z699 u94 94),Z5589,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1813 u67 67),Z2851,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5820 u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R (R Z2024 u104 104) u111 111),(R u64 (R u62 Z3266 62) 64),(R (R Z4855 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5124 u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6468,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2292 u76 76),Z3641⟩,⟨⟨Z472,(R Z5400 u120 120),Z472,Z472⟩,⟨(R u95 (R Z1604 u87 87) 95),Z7108,(R u95 (R Z1604 u87 87) 95),(R u95 (R Z1604 u87 87) 95)⟩,(R Z2634 u52 52),(R (R Z4021 u12 12) u76 76)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5647 u120 120),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R u116 Z1858 116),(R u121 Z2954 121),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z1044,(R Z5850 u120 120),Z1044,Z1044⟩,(R u121 Z2115 121),Z3328,(R (R Z4876 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4903 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z6076,Z1114,Z1114⟩,(R Z2183 u122 122),Z3443⟩,⟨⟨Z298,(R Z5174 u84 84),Z298,Z298⟩,⟨(R u95 Z1378 95),Z6890,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5493,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1712,Z7358,Z1712,Z1712⟩,Z2735,(R Z4580 u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z5735 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1924,(R u57 Z3034 57),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5014,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,Z6236,Z1197,Z1197⟩,Z2239,Z3512⟩,⟨⟨(R u7 Z337 7),Z5266,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1421,Z6942,Z1421,Z1421⟩,(R u40 Z2463 40),Z3786⟩,⟨⟨Z650,(R Z5563 u120 120),Z650,Z650⟩,⟨(R u114 Z1758 114),(R Z7594 u111 111),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u126 (R u114 Z2815 114) 126),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨(R u114 Z899 114),(R Z5787 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u40 (R u7 Z1984 7) 40),(R u126 (R u121 Z3151 121) 126),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5068 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1268 121),Z6348,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2268 u12 12),Z3575⟩,⟨⟨(R u65 Z418 65),(R Z5324 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1580 95),Z7060,(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R u121 Z2548 121),Z3841⟩,⟨⟨(R Z704 u94 94),(R Z5605 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1817 u67 67),(R (R Z2873 u87 87) u120 120),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z971,Z5830,Z971,Z971⟩,(R u40 Z2047 40),(R u64 (R u62 Z3276 62) 64),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5135 u84 84) u120 120),Z247,Z247⟩,⟨Z1322,(R Z6524 u111 111),Z1322,Z1322⟩,Z2310,Z3647⟩,⟨⟨Z484,Z5424,Z484,Z484⟩,⟨(R u95 Z1637 95),Z7129,(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R u116 Z2643 116),Z4072⟩,⟨⟨(R Z780 u12 12),Z5652,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1871,(R u121 Z2958 121),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z1058,Z5864,Z1058,Z1058⟩,(R u121 Z2123 121),Z3375,(R (R Z4881 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4918 u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),Z6104,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2188 u122 122),Z3451⟩,⟨⟨(R u7 Z314 7),(R Z5185 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 Z1386 95),Z6895,(R u95 Z1386 95),(R u95 Z1386 95)⟩,Z2396,Z3733⟩,⟨⟨Z599,(R Z5506 u120 120),Z599,Z599⟩,⟨(R Z1738 u50 50),Z7502,(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z2748,(R Z4724 u120 120)⟩,⟨⟨(R u65 Z847 65),Z5748,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u40 Z1937 40),(R u121 Z3048 121),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5039 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1206,Z6252,Z1206,Z1206⟩,Z2243,Z3531⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5285,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6955,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R (R Z2503 u111 111) u128 128),Z3803⟩,⟨⟨Z654,(R Z5578 u120 120),Z654,Z654⟩,⟨Z1787,Z7639,Z1787,Z1787⟩,Z2826,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩,⟨⟨(R u114 Z910 114),Z5794,(R u114 Z910 114),(R u114 Z910 114)⟩,(R u7 Z1992 7),(R u126 Z3197 126),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z5072 u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z6400,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2274,Z3593⟩,⟨⟨(R u65 Z427 65),(R Z5360 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1586 95),Z7072,(R u95 Z1586 95),(R u95 Z1586 95)⟩,(R u116 (R u114 Z2590 114) 116),Z3860⟩,⟨⟨(R u7 Z714 7),(R Z5614 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u40 Z1823 40),(R Z2877 u87 87),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R Z992 u52 52),(R Z5836 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,(R u40 Z2055 40),(R u64 (R u62 Z3280 62) 64),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R Z5148 u84 84),Z270,Z270⟩,⟨(R Z1338 u122 122),Z6628,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2339,Z3663⟩,⟨⟨(R Z488 u76 76),Z5445,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7177,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u116 Z2647 116),(R Z4143 u84 84)⟩,⟨⟨Z788,(R Z5669 u120 120),Z788,Z788⟩,Z1895,(R u121 Z2962 121),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z1074,(R Z5869 u120 120),Z1074,Z1074⟩,Z2131,Z3385,(R (R (R Z4886 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4933,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z6172,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2198,Z3472⟩,⟨⟨(R u71 Z320 71),(R Z5205 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1396,Z6919,Z1396,Z1396⟩,Z2413,Z3739⟩,⟨⟨Z624,Z5519,Z624,Z624⟩,⟨(R u114 Z1746 114),Z7518,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2764,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5765 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1971 u104 104),(R u121 Z3058 121),(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5049,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z6284 u111 111),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2248,Z3563⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5294,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1447,Z6978,Z1447,Z1447⟩,Z2507,Z3823⟩,⟨⟨Z680,Z5583,Z680,Z680⟩,⟨Z1793,Z7765,Z1793,Z1793⟩,Z2836,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨Z940,Z5809,Z940,Z940⟩,(R u7 Z1997 7),Z3211,(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5100 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1282,Z6428,Z1282,Z1282⟩,Z2282,Z3613⟩,⟨⟨Z436,(R Z5379 u120 120),Z436,Z436⟩,⟨(R u95 Z1598 95),Z7089,(R u95 Z1598 95),(R u95 Z1598 95)⟩,(R u116 (R u114 Z2602 114) 116),Z3866⟩,⟨⟨(R u71 Z733 71),(R Z5635 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u68 Z1848 68),(R u57 Z2940 57),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z1027,Z5845,Z1027,Z1027⟩,(R u57 Z2095 57),Z3320,(R (R Z4872 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R Z5155 u84 84),Z288,Z288⟩,⟨Z1349,Z6700,Z1349,Z1349⟩,Z2346,Z3690⟩,⟨⟨(R Z492 u76 76),(R Z5470 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1689 65),Z7300,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2658,(R Z4412 u120 120)⟩,⟨⟨Z800,Z5678,Z800,Z800⟩,Z1905,(R u57 Z3019 57),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z1079,Z6032,Z1079,Z1079⟩,(R (R Z2159 u46 46) u58 58),Z3413,(R (R (R Z4895 u12 12) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4900 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,Z6052,Z1103,Z1103⟩,Z2171,Z3427⟩,⟨⟨Z295,(R (R Z5169 u84 84) u120 120),Z295,Z295⟩,⟨Z1370,Z6887,Z1370,Z1370⟩,(R u126 Z2384 126),Z3708⟩,⟨⟨(R Z518 u12 12),Z5490,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1701 65),Z7342,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R u114 Z2706 114) 116),Z4485⟩,⟨⟨Z811,(R Z5702 u120 120),Z811,Z811⟩,Z1921,(R u57 Z3031 57),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4976 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1184,Z6192,Z1184,Z1184⟩,(R Z2236 u111 111),Z3503⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5245,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1407,Z6933,Z1407,Z1407⟩,Z2454,Z3757⟩,⟨⟨Z646,(R Z5548 u120 120),Z646,Z646⟩,⟨(R u114 Z1754 114),Z7590,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u126 (R u114 Z2803 114) 126),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z885,(R Z5783 u120 120),Z885,Z885⟩,(R Z1976 u104 104),(R (R Z3095 u52 52) u58 58),(R (R (R Z4835 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),Z6308,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2259,Z3570⟩,⟨⟨(R u1 Z392 1),(R Z5310 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1485 95),Z6995,(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u121 (R u114 Z2542 114) 121),Z3835⟩,⟨⟨(R Z701 u94 94),Z5591,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1814 u67 67),Z2862,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5821,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u40 Z2041 40),(R u64 (R u62 Z3267 62) 64),(R (R (R Z4856 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5125 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6472,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2293 u76 76),Z3642⟩,⟨⟨Z473,(R Z5415 u120 120),Z473,Z473⟩,⟨(R u95 (R Z1605 u87 87) 95),Z7112,(R u95 (R Z1605 u87 87) 95),(R u95 (R Z1605 u87 87) 95)⟩,(R Z2635 u52 52),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5648,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R u68 Z1859 68),(R u121 Z2955 121),(R (R Z4798 u12 12) u76 76)⟩,⟨⟨Z1046,(R Z5851 u120 120),Z1046,Z1046⟩,(R u121 Z2117 121),Z3339,(R (R Z4878 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4904 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),Z6080,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2185 u122 122),Z3445⟩,⟨⟨(R u7 Z302 7),(R (R Z5175 u84 84) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u95 Z1379 95),Z6891,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u126 Z2391 126),Z3725⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5500 u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1723,Z7413,Z1723,Z1723⟩,(R (R Z2740 u54 54) u61 61),Z4595⟩,⟨⟨(R u65 Z840 65),Z5736,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u40 Z1925 40),(R u121 Z3045 121),(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5018 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z6240,Z1200,Z1200⟩,(R Z2240 u111 111),Z3519⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5270,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1424,Z6946,Z1424,Z1424⟩,(R u40 Z2472 40),Z3787⟩,⟨⟨Z651,(R Z5569 u120 120),Z651,Z651⟩,⟨Z1760,Z7596,Z1760,Z1760⟩,(R u126 (R u114 Z2816 114) 126),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨Z907,Z5788,Z907,Z907⟩,(R u40 (R u7 Z1986 7) 40),(R u126 (R u121 Z3155 121) 126),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z5069 u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u121 Z1270 121),Z6356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2269,Z3579⟩,⟨⟨(R u65 Z421 65),(R Z5337 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1582 95),Z7061,(R u95 Z1582 95),(R u95 Z1582 95)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨Z705,Z5606,Z705,Z705⟩,Z1818,(R (R Z2874 u87 87) u120 120),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z972,(R Z5832 u120 120),Z972,Z972⟩,(R u40 Z2052 40),(R u64 (R u62 Z3277 62) 64),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R Z5141 u84 84),Z267,Z267⟩,⟨Z1328,Z6532,Z1328,Z1328⟩,(R (R Z2316 u46 46) u61 61),Z3649⟩,⟨⟨Z485,(R Z5428 u120 120),Z485,Z485⟩,⟨(R u95 Z1638 95),Z7130,(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R u116 Z2644 116),Z4096⟩,⟨⟨Z782,Z5653,Z782,Z782⟩,Z1879,(R u121 Z2959 121),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R Z1070 u87 87),(R Z5866 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u121 Z2125 121),Z3380,(R (R Z4882 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4919 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),Z6108,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2189,Z3469⟩,⟨⟨(R u7 Z316 7),(R (R Z5187 u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1391,Z6897,Z1391,Z1391⟩,Z2402,Z3735⟩,⟨⟨Z609,(R Z5507 u120 120),Z609,Z609⟩,⟨Z1740,Z7504,Z1740,Z1740⟩,Z2757,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5750 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1957,(R u121 Z3055 121),(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5040,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1207,Z6256,Z1207,Z1207⟩,Z2244,Z3545⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z5288,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6959,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3805⟩,⟨⟨Z657,Z5579,Z657,Z657⟩,⟨Z1788,Z7689,Z1788,Z1788⟩,Z2827,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z5799 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1993 7),(R u126 Z3198 126),(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z5085 u84 84) u120 120),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z6404,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2276,Z3594⟩,⟨⟨(R u65 Z428 65),Z5366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1589 95),Z7074,(R u95 Z1589 95),(R u95 Z1589 95)⟩,(R u114 Z2593 114),Z3861⟩,⟨⟨(R u7 Z716 7),(R Z5622 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u40 Z1829 40),(R u64 (R u40 Z2886 40) 64),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R (R Z994 u4 4) u52 52),Z5837,(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,Z2083,Z3317,(R (R Z4867 u12 12) u76 76)⟩⟩,⟨⟨⟨Z271,(R Z5149 u84 84),Z271,Z271⟩,⟨(R (R Z1339 u94 94) u122 122),Z6632,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2342 u111 111),Z3666⟩,⟨⟨(R Z489 u76 76),(R Z5451 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1663 1),Z7217,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2649 116),Z4248⟩,⟨⟨Z794,Z5675,Z794,Z794⟩,Z1897,(R u121 Z2963 121),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R Z1075 u87 87),(R Z5870 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,Z2136,Z3386,(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4934 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z6176,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,Z3473⟩,⟨⟨(R u71 Z322 71),Z5215,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1398,Z6920,Z1398,Z1398⟩,Z2423,Z3741⟩,⟨⟨Z625,Z5523,Z625,Z625⟩,⟨Z1749,Z7548,Z1749,Z1749⟩,Z2766,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5771 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1972 u104 104),(R u121 Z3059 121),(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5051 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6292,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2250,Z3564⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5295 u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6982,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u57 Z2518 57),Z3824⟩,⟨⟨Z687,(R Z5584 u120 120),Z687,Z687⟩,Z1796,Z2838,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩,⟨⟨Z942,Z5812,Z942,Z942⟩,(R u71 Z2016 71),(R u95 Z3255 95),(R (R Z4848 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5112 u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1302,(R Z6440 u111 111),Z1302,Z1302⟩,Z2285,Z3620⟩,⟨⟨Z440,(R Z5387 u120 120),Z440,Z440⟩,⟨(R u95 (R Z1600 u87 87) 95),Z7091,(R u95 (R Z1600 u87 87) 95),(R u95 (R Z1600 u87 87) 95)⟩,(R (R u114 Z2611 114) u122 122),Z3868⟩,⟨⟨(R u71 Z736 71),Z5636,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u116 Z1852 116),(R u57 Z2941 57),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z1030,Z5846,Z1030,Z1030⟩,(R u57 Z2100 57),Z3322,(R (R (R Z4873 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z289,(R Z5157 u84 84),Z289,Z289⟩,⟨(R Z1363 u31 31),(R Z6708 u111 111),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R Z2347 u111 111),Z3691⟩,⟨⟨Z493,Z5476,Z493,Z493⟩,⟨(R u65 Z1692 65),Z7303,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2665,Z4416⟩,⟨⟨Z804,Z5679,Z804,Z804⟩,Z1909,(R u57 Z3020 57),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨Z1082,Z6036,Z1082,Z1082⟩,(R (R Z2161 u46 46) u58 58),Z3415,(R (R Z4896 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z6056,Z1105,Z1105⟩,Z2177,Z3430⟩,⟨⟨Z296,(R Z5170 u84 84),Z296,Z296⟩,⟨(R u95 Z1372 95),Z6888,(R u95 Z1372 95),(R u95 Z1372 95)⟩,(R u126 Z2386 126),Z3710⟩,⟨⟨Z519,(R Z5491 u120 120),Z519,Z519⟩,⟨(R u65 Z1703 65),Z7346,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z4544 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5714 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1922,(R u57 Z3032 57),(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4988 u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1193,Z6196,Z1193,Z1193⟩,(R Z2237 u111 111),Z3505⟩,⟨⟨Z334,Z5249,Z334,Z334⟩,⟨Z1409,Z6938,Z1409,Z1409⟩,(R u40 Z2459 40),Z3763⟩,⟨⟨Z647,(R Z5556 u120 120),Z647,Z647⟩,⟨(R u114 Z1755 114),Z7591,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u126 Z2806 126),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z895,Z5784,Z895,Z895⟩,Z1977,(R u116 Z3117 116),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z6312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2264 u12 12),Z3572⟩,⟨⟨(R u1 Z398 1),(R Z5311 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1487 95),Z6997,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u121 Z2544 121),Z3837⟩,⟨⟨(R Z702 u94 94),(R Z5595 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1815 u67 67),Z2865,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5828,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u40 Z2042 40),(R u64 (R u62 Z3268 62) 64),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5129 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1316,(R Z6484 u111 111),Z1316,Z1316⟩,(R Z2294 u76 76),Z3644⟩,⟨⟨Z476,(R Z5416 u120 120),Z476,Z476⟩,⟨Z1606,Z7122,Z1606,Z1606⟩,(R u116 Z2640 116),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5650 u120 120),Z758,Z758⟩,(R u116 (R u68 Z1860 68) 116),(R u121 Z2956 121),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z1054,Z5852,Z1054,Z1054⟩,(R u121 Z2119 121),Z3372,(R (R Z4879 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4905 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),(R Z6092 u111 111),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2186 u122 122),Z3446⟩,⟨⟨(R u7 Z303 7),(R Z5176 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u95 Z1384 95),Z6893,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R u126 Z2393 126),Z3726⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5501,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1734,Z7491,Z1734,Z1734⟩,(R (R Z2741 u54 54) u61 61),Z4644⟩,⟨⟨(R u65 Z843 65),(R Z5744 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u40 Z1928 40),(R u121 Z3046 121),(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5026 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z6244,Z1203,Z1203⟩,(R Z2241 u111 111),Z3527⟩,⟨⟨(R u7 Z342 7),(R Z5274 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,Z6949,Z1427,Z1427⟩,Z2493,Z3792⟩,⟨⟨Z652,Z5570,Z652,Z652⟩,⟨Z1765,Z7614,Z1765,Z1765⟩,(R u126 Z2818 126),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R u114 Z908 114),Z5792,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u40 (R u7 Z1987 7) 40),(R u126 (R u121 Z3156 121) 126),(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z5070 u84 84) u120 120),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u121 Z1271 121),Z6372,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2270,Z3589⟩,⟨⟨(R u65 Z422 65),Z5354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1583 95),Z7064,(R u95 Z1583 95),(R u95 Z1583 95)⟩,(R u121 Z2551 121),Z3858⟩,⟨⟨(R u7 Z707 7),Z5612,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u40 Z1819 40),(R (R Z2875 u87 87) u120 120),(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨Z975,Z5834,Z975,Z975⟩,(R u40 Z2053 40),(R u64 (R u62 Z3278 62) 64),(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R (R Z5145 u84 84) u120 120),Z268,Z268⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6560 u111 111),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R Z2318 u46 46) u61 61),Z3651⟩,⟨⟨Z486,(R Z5440 u120 120),Z486,Z486⟩,⟨(R u95 Z1640 95),Z7133,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u116 Z2645 116),Z4108⟩,⟨⟨(R Z783 u12 12),Z5656,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1893,(R u121 Z2960 121),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R Z1072 u87 87),(R Z5867 u120 120),(R Z1072 u87 87),(R Z1072 u87 87)⟩,(R u121 Z2126 121),Z3382,(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),Z6112,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2194,Z3470⟩,⟨⟨(R u7 Z317 7),(R Z5188 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1394,(R Z6898 u111 111),Z1394,Z1394⟩,Z2404,Z3737⟩,⟨⟨Z620,Z5511,Z620,Z620⟩,⟨(R u114 Z1741 114),Z7508,(R u114 Z1741 114),(R u114 Z1741 114)⟩,Z2758,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5751 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1959,(R u121 Z3056 121),(R (R Z4826 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5047,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1222,Z6268,Z1222,Z1222⟩,Z2245,Z3547⟩,⟨⟨(R u71 Z362 71),(R Z5289 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6961,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3806⟩,⟨⟨Z663,Z5580,Z663,Z663⟩,⟨Z1790,Z7693,Z1790,Z1790⟩,Z2830,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨Z926,Z5800,Z926,Z926⟩,(R u7 Z1995 7),(R u126 Z3207 126),(R (R Z4845 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z5092 u84 84),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),Z6412,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2279,Z3595⟩,⟨⟨(R u65 Z430 65),(R Z5370 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1592 95),Z7075,(R u95 Z1592 95),(R u95 Z1592 95)⟩,(R u114 Z2596 114),Z3862⟩,⟨⟨(R u7 Z720 7),(R Z5629 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1846,(R u40 Z2888 40),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨Z1023,Z5843,Z1023,Z1023⟩,(R u57 Z2086 57),Z3318,(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨Z272,(R Z5153 u84 84),Z272,Z272⟩,⟨(R (R Z1340 u94 94) u122 122),Z6652,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R Z2344 u111 111),Z3670⟩,⟨⟨(R Z490 u76 76),Z5457,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1666 1),Z7294,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2651,(R Z4360 u120 120)⟩,⟨⟨Z798,Z5676,Z798,Z798⟩,Z1898,(R (R u121 Z2964 121) u122 122),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z1076,Z5871,Z1076,Z1076⟩,Z2151,Z3388,(R (R Z4888 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4949 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z6180,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2224,Z3475⟩,⟨⟨(R u71 Z324 71),(R Z5219 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1399,Z6924,Z1399,Z1399⟩,Z2425,Z3750⟩,⟨⟨Z629,(R Z5529 u120 120),Z629,Z629⟩,⟨(R u114 Z1750 114),Z7568,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2767,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z859,Z5772,Z859,Z859⟩,(R Z1973 u104 104),(R u121 Z3060 121),(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5053,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z6296,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2253,Z3566⟩,⟨⟨(R u71 Z368 71),Z5296,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6986,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u121 (R u114 Z2535 114) 121),Z3825⟩,⟨⟨Z689,(R Z5585 u120 120),Z689,Z689⟩,Z1799,Z2848,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨Z943,(R Z5814 u120 120),Z943,Z943⟩,(R u71 Z2019 71),(R (R Z3258 u111 111) u128 128),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6448,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2290 u76 76),Z3632⟩,⟨⟨Z459,Z5390,Z459,Z459⟩,⟨(R u95 (R Z1601 u87 87) 95),Z7097,(R u95 (R Z1601 u87 87) 95),(R u95 (R Z1601 u87 87) 95)⟩,Z2613,Z3875⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5637,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R u68 Z1853 68),(R u57 Z2947 57),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5847 u120 120),Z1032,Z1032⟩,(R u57 Z2102 57),Z3324,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R Z5158 u84 84),Z290,Z290⟩,⟨(R Z1364 u31 31),Z6884,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u126 Z2377 126),Z3692⟩,⟨⟨(R Z514 u12 12),(R Z5478 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1694 65),Z7320,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u114 Z2694 114) 116),(R Z4460 u120 120)⟩,⟨⟨(R Z805 u76 76),(R Z5684 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1914,(R u57 Z3021 57),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z1088,Z6040,Z1088,Z1088⟩,(R (R Z2162 u46 46) u58 58),Z3422,(R (R Z4897 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19628 ok19628)
