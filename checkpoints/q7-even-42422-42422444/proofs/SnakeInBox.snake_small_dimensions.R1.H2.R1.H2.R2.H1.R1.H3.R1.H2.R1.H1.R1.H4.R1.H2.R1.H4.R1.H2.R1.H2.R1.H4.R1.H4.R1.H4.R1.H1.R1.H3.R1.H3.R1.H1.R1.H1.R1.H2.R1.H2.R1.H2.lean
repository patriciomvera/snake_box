import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s17542 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 918844283200045128) (lf 1138821) (lf 1138821)) (lf 1126004373065261234) (lf 128108608659657) (lf 1035913683047809052)) (node (node (lf 117110136283283) (lf 8855464099248444571744) (lf 117110136283283) (lf 117110136283283)) (lf 860233) (lf 2007219) (lf 116556286296104)) (node (node (lf 12013838499) (lf 1130514568285077542) (lf 12013838499) (lf 12013838499)) (lf 5973401623) (lf 3293463) (lf 981883682867068980)) (node (node (lf 3959873587) (lf 1441880) (lf 3959873587) (lf 3959873587)) (lf 7181492323) (lf 3359091) (lf 954865384040333370))) (node (node (node (lf 10000375941) (lf 1080973869785677896) (lf 10000375941) (lf 10000375941)) (lf 860289795624386718) (lf 1126030764565946594) (lf 85770363666460)) (node (node (lf 12282224791) (lf 126452293894246) (lf 12282224791) (lf 12282224791)) (lf 8043708269824413548682) (lf 8121147495) (lf 131949449314344)) (node (node (lf 125906229436549) (lf 13154451524) (lf 125906229436549) (lf 125906229436549)) (lf 66526963769417) (lf 3359031) (lf 8486340043499488362550)) (node (node (lf 101716973740197) (lf 1071961176730878014) (lf 101716973740197) (lf 101716973740197)) (lf 1603336999258325028) (lf 9328656424) (lf 102263038083130))) (node (node (node (lf 774704907278172292) (lf 963886876946251860) (lf 774704907278172292) (lf 774704907278172292)) (lf 46734412161093) (lf 69826572574823) (lf 837769590141796392)) (node (node (lf 50031738724379) (lf 138004682309742) (lf 50031738724379) (lf 50031738724379)) (lf 16040714443) (lf 2056427) (lf 1008900882584829996)) (node (node (lf 10920940896786378440740) (lf 747687707492532260) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 14832853197) (lf 3178833) (lf 918834387595395126)) (node (lf 101717107957927) (lf 128108608643239) (lf 9329115200) (lf 1026937269984591936))) (node (node (node (lf 1812127763) (lf 8855446079352376918102) (lf 1812127763) (lf 1812127763)) (lf 117111747289221) (lf 132507124990184) (lf 128649974513704)) (node (node (lf 121506572230805) (lf 16443015204) (lf 121506572230805) (lf 121506572230805)) (lf 8043744303020015894674) (lf 69826438225983) (lf 1035926877187342388)) (node (node (lf 1062946280693858444) (lf 1044942875085570116) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1008928926708973774) (lf 3375461) (lf 1080963974181027894)) (node (lf 31339772813353) (lf 66528037642343) (lf 85766202261532) (lf 1053965465221333056)))) (node (node (node (node (lf 1597575) (lf 981894677983346760) (lf 1597575) (lf 1597575)) (lf 12685107381) (lf 131957033582820) (lf 8265042150715703230492)) (node (node (lf 12147925125) (lf 1080987064327864416) (lf 12147925125) (lf 12147925125)) (lf 13490487432) (lf 2023603) (lf 119854821228584)) (node (node (lf 1017911383462019235) (lf 138002265882666) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 122060220809366) (lf 3522845) (lf 1026919679140855860)) (node (node (lf 12148170899) (lf 104465953177656) (lf 12148170899) (lf 12148170899)) (lf 15369789603) (lf 3252619) (lf 963872582892437562))) (node (node (node (lf 13221666949) (lf 981896877006602316) (lf 13221666949) (lf 13221666949)) (lf 105015575691422) (lf 15906726117) (lf 98960341893160)) (node (node (lf 7896026205551422750854) (lf 131949852033136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8634058124478159274122) (lf 8523800663) (lf 819749698234925100)) (node (node (lf 1026919682161262724) (lf 11812274264) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1558297154224275482) (lf 3506491) (lf 918834384642506806)) (node (node (lf 103915996881045) (lf 1071984266475061352) (lf 103915996881045) (lf 103915996881045)) (lf 128108474179749) (lf 9060679720) (lf 109959216431168))) (node (node (node (lf 7527046286980775231620) (lf 8855446078252865290324) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 112713432342723) (lf 132507192090831) (lf 100064014286888)) (node (node (lf 102815008776339) (lf 16845537300) (lf 102815008776339) (lf 102815008776339)) (lf 5839167571) (lf 2056413) (lf 819754092523339828)) (node (node (lf 1342130966025822242) (lf 882795696313892900) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 15101304989) (lf 3424597) (lf 963870383869182006)) (node (lf 105015642841255) (lf 131407143526567) (lf 1026937272601968724) (lf 116556286296128))) (node (node (node (lf 12013707411) (lf 1080981566367072342) (lf 12013707411) (lf 12013707411)) (lf 7822338331541218279556) (lf 132506990739632) (lf 1026930672914726952)) (node (node (lf 990895282651873420) (lf 16443179064) (lf 990895282651873420) (lf 990895282651873420)) (lf 1531272257522515988) (lf 1040449) (lf 98964502741044)) (node (node (lf 12819243183) (lf 11812388886) (lf 12819243183) (lf 12819243183)) (lf 1008928926440472734) (lf 3539301) (lf 981886979388473402)) (node (lf 66524279136297) (lf 57731273269289) (lf 774704906270769180) (lf 1035953265466703936)))) (node (node (node (node (lf 1335443) (lf 1026930674257133640) (lf 1335443) (lf 1335443)) (lf 12685058205) (lf 1925227) (lf 963856090218020892)) (node (node (lf 117110136283269) (lf 1035953267077333092) (lf 117110136283269) (lf 117110136283269)) (lf 1663051) (lf 1859795) (lf 1035953265466703912)) (node (node (lf 55528894308389) (lf 1130514569895690302) (lf 55528894308389) (lf 55528894308389)) (lf 53332287348821) (lf 3440941) (lf 1080962874669400116)) (node (node (lf 12550824099) (lf 7231979450987862016036) (lf 12550824099) (lf 12550824099)) (lf 15772442819) (lf 3473785) (lf 981886981804605498))) (node (node (node (lf 1368199) (lf 1035940072535146572) (lf 1368199) (lf 1368199)) (lf 614467) (lf 16175177933) (lf 963869282075574312)) (node (node (lf 12416360585) (lf 2056328) (lf 12416360585) (lf 12416360585)) (lf 112713566560397) (lf 16577781975) (lf 954857684640202796)) (node (node (lf 100617059360931) (lf 127552476479576) (lf 100617059360931) (lf 100617059360931)) (lf 121510733373595) (lf 3227975) (lf 1026920777310011446)) (node (node (lf 9002857884217955877012) (lf 8560172060188781084734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003056068993060733092) (lf 98965375615028) (lf 1008918473160097856))) (node (node (node (lf 1302663) (lf 1026937271326900308) (lf 1302663) (lf 1302663)) (lf 125907840311491) (lf 1080995317913796814) (lf 109955995140136)) (node (node (lf 8043492070650799079562) (lf 1130507970141470742) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14698586323) (lf 2007229) (lf 837768495193604148)) (node (node (lf 20133027876) (lf 91268861067302) (lf 20133027876) (lf 20133027876)) (lf 1826911) (lf 3359067) (lf 1008906380545622070)) (node (lf 7010591510958326464662) (lf 1108013067185963174) (lf 123154631475296) (lf 1026938369496236096))) (node (node (node (lf 14161207443) (lf 8634112174264247173210) (lf 14161207443) (lf 14161207443)) (lf 6912925769) (lf 811091) (lf 109959619084328)) (node (node (lf 12819095707) (lf 2007128) (lf 12819095707) (lf 12819095707)) (lf 121510330671253) (lf 925793) (lf 918833288083767348)) (node (node (lf 16040583343) (lf 909809594007109654) (lf 16040583343) (lf 16040583343)) (lf 15101313244) (lf 3457383) (lf 1053944574500143162)) (node (lf 66524816023593) (lf 66527500738633) (lf 819740902141902876) (lf 1053968763756265536)))) (node (node (node (node (lf 9463472261) (lf 1035937873914544200) (lf 9463472261) (lf 9463472261)) (lf 69823350956091) (lf 1630363545428901930) (lf 8634112140179386712092)) (node (node (lf 152837887811602) (lf 1080989263351119972) (lf 152837887811602) (lf 152837887811602)) (lf 129206375243971) (lf 2007269) (lf 1080990361923141672)) (node (node (lf 125906229436579) (lf 1130534363252768862) (lf 125906229436579) (lf 125906229436579)) (lf 66526426882121) (lf 3391797) (lf 7822257256844736544822)) (node (node (lf 1387139475112869924) (lf 909818390100131878) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 57731139018789) (lf 3219847) (lf 1035930177333149754))) (node (node (node (lf 1269899) (lf 8265105231896812109908) (lf 1269899) (lf 1269899)) (lf 14161633475) (lf 15906480301) (lf 1035926877187244072)) (node (node (lf 101165137297544) (lf 138001461084222) (lf 101165137297544) (lf 101165137297544)) (lf 1062970472097464460) (lf 8121032793) (lf 918828890037256236)) (node (node (lf 1035923583015338118) (lf 882787999732498454) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9224371956933029675162) (lf 3440973) (lf 100063611715638)) (node (lf 30239992635415) (lf 7047274535) (lf 102263910498362) (lf 112158642372672))) (node (node (node (lf 1695919) (lf 116556689244244) (lf 1695919) (lf 1695919)) (lf 125908377215173) (lf 1974385) (lf 119852807749672)) (node (node (lf 1286173) (lf 137999044395034) (lf 1286173) (lf 1286173)) (lf 14430134467) (lf 1126034063100707004) (lf 963869282075672628)) (node (node (lf 103915460010125) (lf 882806691430170680) (lf 103915460010125) (lf 103915460010125)) (lf 123710025195735) (lf 3490139) (lf 1035927977907241014)) (node (lf 9076653869361651826838) (lf 62129454243941) (lf 128652189565034) (lf 1053962166686400576))) (node (node (node (lf 46732801187861) (lf 1053962168028708954) (lf 46732801187861) (lf 46732801187861)) (lf 1646665) (lf 2023669) (lf 1008922871206674472)) (node (node (lf 14966841503) (lf 16846225512) (lf 14966841503) (lf 14966841503)) (lf 9003002017000365523092) (lf 3383707) (lf 954862085505450036)) (node (node (lf 16107577516) (lf 101166210285606) (lf 16107577516) (lf 16107577516)) (lf 1843420) (lf 3457387) (lf 900822188109135930)) (node (lf 32439015923739) (lf 66528037642281) (lf 918820090991345692) (lf 128651317035072))))) (node (node (node (node (node (lf 1204357) (lf 8265096218100487585864) (lf 1204357) (lf 1204357)) (lf 9224227824150620029082) (lf 132506789404873) (lf 1053928081825726492)) (node (node (lf 10537312389) (lf 1026943868396666976) (lf 10537312389) (lf 10537312389)) (lf 5973286981) (lf 2056439) (lf 116556688949288)) (node (node (lf 15235063971) (lf 1130525563401519142) (lf 15235063971) (lf 15235063971)) (lf 6376054807) (lf 3326231) (lf 981883683269722164)) (node (node (lf 12282405043) (lf 14899609694) (lf 12282405043) (lf 12282405043)) (lf 15504023779) (lf 3391859) (lf 8043744288718243676218))) (node (node (node (lf 11074117765) (lf 1080973870188331080) (lf 11074117765) (lf 11074117765)) (lf 105015844192430) (lf 1126030764565946570) (lf 94566053412904)) (node (node (lf 14429708439) (lf 1080992561483350122) (lf 14429708439) (lf 14429708439)) (lf 8634004080183119200394) (lf 8121147479) (lf 131949851967528)) (node (node (lf 810742502000967812) (lf 130851011412010) (lf 810742502000967812) (lf 810742502000967812)) (lf 1794139) (lf 3408183) (lf 8633913996089433210934)) (node (node (lf 101716973740181) (lf 999906881227702340) (lf 101716973740181) (lf 101716973740181)) (lf 1603338648727093284) (lf 116557292929064) (lf 954873077803057216))) (node (node (node (lf 918820095354028164) (lf 981901275053113428) (lf 918820095354028164) (lf 918820095354028164)) (lf 55530505183301) (lf 69826438324327) (lf 100059853537320)) (node (node (lf 1270046982634954770) (lf 2056332) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 16040845519) (lf 2056411) (lf 1008900882987483180)) (node (node (lf 1333122668064743460) (lf 96768030244900) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 14832853149) (lf 3244369) (lf 918834387998048310)) (node (lf 105015777091751) (lf 135805726957799) (lf 9060728896) (lf 1035944469373550656))) (node (node (node (lf 5570224147) (lf 1008923972329013334) (lf 5570224147) (lf 5570224147)) (lf 125907840311429) (lf 1085498367919587504) (lf 131948912050216)) (node (node (lf 846763051944411276) (lf 16845668388) (lf 846763051944411276) (lf 846763051944411276)) (lf 1744981) (lf 1040505) (lf 1053941275965259828)) (node (node (lf 1062952877965025420) (lf 1044946173620453450) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8265145767599913156766) (lf 3391845) (lf 100064014827574)) (node (lf 66524279136309) (lf 62129454243881) (lf 85769960357916) (lf 1080987063388209216)))) (node (node (node (node (lf 1204363) (lf 1008916276150272072) (lf 1204363) (lf 1204363)) (lf 12685107373) (lf 128108541542600) (lf 900805695434719260)) (node (node (lf 14295408773) (lf 123153759010912) (lf 14295408773) (lf 14295408773)) (lf 127556839309448) (lf 2056419) (lf 1026943867054456872)) (node (node (lf 1351717) (lf 138003608223786) (lf 1351717) (lf 1351717)) (lf 1108007568553951382) (lf 3522857) (lf 1035926878395613236)) (node (node (lf 12550856883) (lf 12751405118) (lf 12550856883) (lf 12550856883)) (lf 15772475619) (lf 3375481) (lf 963872583295090746))) (node (node (node (lf 13221798021) (lf 1008918474770874444) (lf 13221798021) (lf 13221798021)) (lf 860289795624386718) (lf 15906726093) (lf 900818886352863272)) (node (node (lf 10134659209) (lf 137998776729622) (lf 10134659209) (lf 10134659209)) (lf 1679437) (lf 7986798679) (lf 819749698637578284)) (node (node (lf 8412526040113556504708) (lf 855785093397463096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1558295504352788506) (lf 3350935) (lf 954863182198341686)) (node (node (lf 9002857885867424759972) (lf 7453340390867895566392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 130307497435301) (lf 9329115176) (lf 109959619084352))) (node (node (node (lf 1302667) (lf 1008922873220038740) (lf 1302667) (lf 1302667)) (lf 117111478853827) (lf 132507192090799) (lf 102258876825640)) (node (node (lf 120409073901723) (lf 16442900502) (lf 120409073901723) (lf 120409073901723)) (lf 6107603027) (lf 2056381) (lf 819754096281436212)) (node (node (lf 1417261) (lf 855775198061248550) (lf 1417261) (lf 1417261)) (lf 14832804045) (lf 3473749) (lf 963870384271835190)) (node (lf 100617327796375) (lf 1108016365787996386) (lf 116557293224020) (lf 116556688949312))) (node (node (node (lf 14161191059) (lf 1080981566769725526) (lf 14161191059) (lf 14161191059)) (lf 8412634141899923931268) (lf 974947) (lf 1035937872303685672)) (node (node (lf 8117414155484147122316) (lf 16845881406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1531270608053633044) (lf 991345) (lf 7822320306140008218676)) (node (node (lf 16040468655) (lf 10067050518) (lf 16040468655) (lf 16040468655)) (lf 1004422578034032798) (lf 3359079) (lf 1008908577555349562)) (node (lf 35737953542185) (lf 66528037642341) (lf 810733699129049116) (lf 1080989262411497536)))) (node (node (node (node (lf 1597587) (lf 8634112164368642523208) (lf 1597587) (lf 1597587)) (lf 12684992669) (lf 61030076604459) (lf 981870488727535644)) (node (node (lf 7822230220957683957892) (lf 1053967665184194660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 58829979623499) (lf 1859763) (lf 1080989262411497512)) (node (node (lf 55528894341157) (lf 1130525565012131902) (lf 55528894341157) (lf 55528894341157)) (lf 48934106603593) (lf 3457325) (lf 98964503199796)) (node (node (lf 12550824083) (lf 8191237164420267802660) (lf 12550824083) (lf 12550824083)) (lf 15772442787) (lf 3506553) (lf 1026922978078392378))) (node (node (node (lf 13490004101) (lf 1053954471044661324) (lf 13490004101) (lf 13490004101)) (lf 13624713411) (lf 16175177901) (lf 981883680853491752)) (node (node (lf 101165137297544) (lf 137999850471462) (lf 101165137297544) (lf 101165137297544)) (lf 121509793849485) (lf 16577781943) (lf 1035922479140831276)) (node (node (lf 127005875298467) (lf 675621317361451028) (lf 127005875298467) (lf 127005875298467)) (lf 122610245066907) (lf 3260743) (lf 1035927976698970166)) (node (node (lf 9002857885867424645268) (lf 8781532989073698357310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9003074083391570215076) (lf 100064886784054) (lf 1035940071326974016))) (node (node (node (lf 1695879) (lf 1035944470581657684) (lf 1695879) (lf 1695879)) (lf 125908377182403) (lf 1080995317913796782) (lf 112155286831144)) (node (node (lf 8043618172539944263818) (lf 1130514567211335702) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14295916739) (lf 1941725) (lf 900818886352961588)) (node (node (lf 103915728511141) (lf 111060070252586) (lf 103915728511141) (lf 103915728511141)) (lf 69825498701911) (lf 3391835) (lf 1026920778652483638)) (node (lf 9076653869361651925158) (lf 1108016365787996326) (lf 125353654681700) (lf 1080981565829988416))) (node (node (node (lf 14161240211) (lf 1035947769116541018) (lf 14161240211) (lf 14161240211)) (lf 179226167279682) (lf 811059) (lf 112158239719464)) (node (node (lf 14966579355) (lf 2056280) (lf 14966579355) (lf 14966579355)) (lf 1098999269653364932) (lf 925761) (lf 7896161325630509187124)) (node (node (lf 132503030849709) (lf 8191264178321450680342) (lf 132503030849709) (lf 132503030849709)) (lf 15101313244) (lf 3359083) (lf 1080966172667019322)) (node (lf 12416639157) (lf 66527500738601) (lf 819740902544556060) (lf 126451891093568)))) (node (node (node (node (lf 10000343173) (lf 8855491107652069310536) (lf 10000343173) (lf 10000343173)) (lf 69823350956087) (lf 1630361895557480490) (lf 1035913684256079900)) (node (node (lf 152837888065559) (lf 125352782266468) (lf 152837888065559) (lf 152837888065559)) (lf 129206509461699) (lf 2007253) (lf 126451891093544)) (node (node (lf 99517413499013) (lf 1130534363923857512) (lf 99517413499013) (lf 99517413499013)) (lf 53332287332425) (lf 3473717) (lf 8043618185729653817398)) (node (node (lf 1387139475112869908) (lf 104465416306730) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1603338648727339076) (lf 3416479) (lf 1053944575440011322))) (node (node (node (lf 1663115) (lf 8412679184486756958292) (lf 1663115) (lf 1663115)) (lf 15235375299) (lf 1957999) (lf 1053941275965161512)) (node (node (lf 12349259912) (lf 138002266390602) (lf 12349259912) (lf 12349259912)) (lf 8707854107422429315212) (lf 8121032761) (lf 954857687458938924)) (node (node (lf 1035927981061849222) (lf 12751831102) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9224362949183415074970) (lf 3457357) (lf 100064014368822)) (node (lf 34638307581975) (lf 7449927719) (lf 102263910547514) (lf 963886874261880896))) (node (node (node (lf 927837191354269830) (lf 981902374564741206) (lf 927837191354269830) (lf 927837191354269830)) (lf 117111478853765) (lf 7584211049) (lf 123151745286184)) (node (node (lf 156132597514260) (lf 1130514567479771162) (lf 156132597514260) (lf 156132597514260)) (lf 14430134419) (lf 8523735135) (lf 981883680853590068)) (node (node (lf 130303739076749) (lf 909828289194442808) (lf 130303739076749) (lf 130303739076749)) (lf 123710025195727) (lf 3244383) (lf 1035927978309894198)) (node (lf 9076653868811560468630) (lf 66527500755045) (lf 131950456012912) (lf 119854821228608))) (node (node (node (lf 10537312403) (lf 1080983765390327898) (lf 10537312403) (lf 10537312403)) (lf 598085) (lf 2056437) (lf 1026937269984591912)) (node (node (lf 1335331) (lf 16846274670) (lf 1335331) (lf 1335331)) (lf 1098999269653250196) (lf 3162391) (lf 8265105214304626065460)) (node (node (lf 1466419) (lf 720938) (lf 1466419) (lf 1466419)) (lf 1859683) (lf 3285391) (lf 900822188511789114)) (node (lf 1414164371814629418) (lf 62129453998121) (lf 963856087936139292) (lf 131949449314368))))) (node (node (node (node (node (lf 1335429) (lf 954873080621727816) (lf 1335429) (lf 1335429)) (lf 1126004373065261210) (lf 132506789388489) (lf 85769960554524)) (node (node (lf 12147990677) (lf 1026943868799320160) (lf 12147990677) (lf 12147990677)) (lf 128106595131529) (lf 2023651) (lf 1008923970718318632)) (node (node (lf 12013854883) (lf 1130534359494672422) (lf 12013854883) (lf 12013854883)) (lf 122609976631447) (lf 3244315) (lf 1008905280631341108)) (node (node (lf 12550840499) (lf 15570698344) (lf 12550840499) (lf 12550840499)) (lf 15772459235) (lf 3424627) (lf 8265105217603160948794))) (node (node (node (lf 13221601413) (lf 109959619477576) (lf 13221601413) (lf 13221601413)) (lf 105015844192414) (lf 1126029664987136202) (lf 94566456066088)) (node (node (lf 14429905047) (lf 1080992561886003306) (lf 14429905047) (lf 14429905047)) (lf 8634058124478226456714) (lf 8121147447) (lf 8456699944)) (node (node (lf 1026919682631049378) (lf 101166882029624) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 52232909840411) (lf 3391803) (lf 837769594302578742)) (node (node (lf 99517816152213) (lf 122057602613336) (lf 99517816152213) (lf 99517816152213)) (lf 128108474425509) (lf 116557561364520) (lf 963880277192015936))) (node (node (node (lf 918828891447050372) (lf 981901275455766612) (lf 918828891447050372) (lf 918828891447050372)) (lf 55531042054213) (lf 1648386740367253610) (lf 1026920777309929512)) (node (node (lf 120407060603027) (lf 1130488178797658132) (lf 120407060603027) (lf 120407060603027)) (lf 1513271053890715720) (lf 2056379) (lf 1035922480349102124)) (node (node (lf 58827831877675) (lf 828752500785348644) (lf 58827831877675) (lf 58827831877675)) (lf 15101305045) (lf 3375445) (lf 954863184614424630)) (node (lf 105015777091735) (lf 131407277777063) (lf 9329164352) (lf 1053958868151468096))) (node (node (node (lf 10134659219) (lf 1035945570093285462) (lf 10134659219) (lf 10134659219)) (lf 125908377182341) (lf 132507124990128) (lf 8053588008)) (node (node (lf 990878240020267148) (lf 2056234) (lf 990878240020267148) (lf 990878240020267148)) (lf 48933972254741) (lf 1040497) (lf 1080962874132135988)) (node (node (lf 1062952877763625100) (lf 855780696156258324) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1008928926708973726) (lf 3457381) (lf 900822184887844922)) (node (lf 35737953558569) (lf 66527500755017) (lf 85770363011100) (lf 123153356161088)))) (node (node (node (node (lf 1335435) (lf 8486529204579442917448) (lf 1335435) (lf 1335435)) (lf 12685107357) (lf 131957033582792) (lf 918820093944234012)) (node (node (lf 14295670933) (lf 8855473108646722584676) (lf 14295670933) (lf 14295670933)) (lf 15570903176) (lf 2056403) (lf 1035951066443415592)) (node (node (lf 29140078370853) (lf 138004682096682) (lf 29140078370853) (lf 29140078370853)) (lf 135254360342678) (lf 3195179) (lf 1053941276905127988)) (node (node (lf 12282388643) (lf 122058542137406) (lf 12282388643) (lf 12282388643)) (lf 15504007363) (lf 3408249) (lf 8265123232001670463546))) (node (node (node (lf 1122439) (lf 1008918475173527628) (lf 1122439) (lf 1122439)) (lf 1597507) (lf 15906726061) (lf 918833285130780712)) (node (node (lf 12416376981) (lf 137999045165082) (lf 12416376981) (lf 12416376981)) (lf 5167996997) (lf 7986798647) (lf 837764096744439852)) (node (node (lf 1026919682631049348) (lf 101164197281848) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 122610379350219) (lf 3547567) (lf 981884780365217846)) (node (node (lf 9002857885867424759956) (lf 1044936275599753272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003074085041039229124) (lf 94567329103916) (lf 954875276826345536))) (node (node (node (lf 1433739) (lf 8486529211176512684116) (lf 1433739) (lf 1433739)) (lf 125907571876035) (lf 132507192058063) (lf 102262634922024)) (node (node (lf 120409073868947) (lf 16845553686) (lf 120409073868947) (lf 120409073868947)) (lf 6107619411) (lf 2007277) (lf 819754096684089396)) (node (node (lf 164929764409380) (lf 882796795825520678) (lf 164929764409380) (lf 164929764409380)) (lf 14832803997) (lf 3490133) (lf 981884782378696758)) (node (lf 105015642742935) (lf 9076870068535266394278) (lf 116557561659476) (lf 981902372551442496))) (node (node (node (lf 10403111059) (lf 117656200872022) (lf 10403111059) (lf 10403111059)) (lf 8412670172895966150788) (lf 974931) (lf 1080973869248479272)) (node (node (lf 990895282651824268) (lf 16443277380) (lf 990895282651824268) (lf 990895282651824268)) (lf 1531272257522401300) (lf 991329) (lf 8265042163909842763828)) (node (node (lf 12819226791) (lf 855780696290476054) (lf 12819226791) (lf 12819226791)) (lf 6510338137) (lf 3408231) (lf 1026922976333267002)) (node (lf 66524816023605) (lf 62129454227529) (lf 810733702887145500) (lf 125352379449408)))) (node (node (node (node (lf 1597603) (lf 8855473093253559795784) (lf 1597603) (lf 1597603)) (lf 851282596235411612) (lf 1630363545429098570) (lf 1008892086491807772)) (node (node (lf 1237015) (lf 1053967665586847844) (lf 1237015) (lf 1237015)) (lf 113813212455107) (lf 1728691) (lf 125352379449384)) (node (node (lf 99517413499043) (lf 1130534361910591562) (lf 99517413499043) (lf 99517413499043)) (lf 66526426882133) (lf 3522861) (lf 7379535399074901999670)) (node (node (lf 6863008549520194945170) (lf 8781478932684030279718) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1876069) (lf 3539321) (lf 8634112156672061128762))) (node (node (node (lf 109960357789828) (lf 1053954471447314508) (lf 109960357789828) (lf 109960357789828)) (lf 14161584323) (lf 15906676941) (lf 1008905279020367912)) (node (node (lf 10067542152) (lf 16845766792) (lf 10067542152) (lf 10067542152)) (lf 121509793800333) (lf 16577650871) (lf 94566053576748)) (node (node (lf 127005875364007) (lf 10067476502) (lf 127005875364007) (lf 127005875364007)) (lf 122610245001371) (lf 3342663) (lf 1053942375476887606)) (node (node (lf 1499191) (lf 909834882774548548) (lf 1499191) (lf 1499191)) (lf 9003074085041038983332) (lf 100064887291958) (lf 1053954470104891456))) (node (node (node (lf 1433759) (lf 1053958869091172436) (lf 1433759) (lf 1433759)) (lf 117111747322053) (lf 1080995317913600174) (lf 116553870213160)) (node (node (lf 8043618171440365453450) (lf 1130534358420930582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14295916691) (lf 1941693) (lf 918833285130879028)) (node (node (lf 97318390243469) (lf 130853696012398) (lf 97318390243469) (lf 97318390243469)) (lf 69825364451415) (lf 3440987) (lf 1026920779055136822)) (node (lf 9076653869361651925142) (lf 1108016365720846502) (lf 126452897874022) (lf 117655797940288))) (node (node (node (lf 7748434236364146507923) (lf 1035947769519194202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 179227241021506) (lf 679987) (lf 112158642372648)) (node (node (lf 12819095703) (lf 16846143582) (lf 12819095703) (lf 12819095703)) (lf 1098999269653364884) (lf 794689) (lf 8265096207105371308084)) (node (node (lf 11879694508) (lf 11812421658) (lf 11879694508) (lf 11879694508)) (lf 15101313244) (lf 3391851) (lf 102262634971194)) (node (lf 12416630964) (lf 57731139051561) (lf 837755300651417628) (lf 126452293746752)))) (node (node (node (node (lf 11074084997) (lf 1053952272021405768) (lf 11074084997) (lf 11074084997)) (lf 69823216705591) (lf 131407411962059) (lf 1053928082765594652)) (node (node (lf 12282159251) (lf 1053968764695822438) (lf 12282159251) (lf 12282159251)) (lf 129207314800843) (lf 2007221) (lf 126452293746728)) (node (node (lf 125906229502117) (lf 9396355114) (lf 125906229502117) (lf 125906229502117)) (lf 66526963769429) (lf 3506485) (lf 8264979114614571089974)) (node (node (lf 1387137825643986964) (lf 101166881636408) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603338648727339044) (lf 3383707) (lf 1053944575842664506))) (node (node (node (lf 112711552835717) (lf 8855401042256591503444) (lf 112711552835717) (lf 112711552835717)) (lf 1017928978064244931) (lf 62129856929895) (lf 98964099989544)) (node (node (lf 12349243528) (lf 138003608567902) (lf 12349243528) (lf 12349243528)) (lf 1062970472097415308) (lf 8120901689) (lf 8265105209906579554348)) (node (node (lf 1035927981531652230) (lf 1146968) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15101305051) (lf 3490125) (lf 900819989085880374)) (node (lf 93696104730989123407855654) (lf 108203214782563847118798886) (lf 125353654517824) (lf 981901273039798336))) (node (node (node (lf 1204243) (lf 981902374967394390) (lf 1204243) (lf 1204243)) (lf 125907571875973) (lf 132507192107185) (lf 125351036977192)) (node (node (lf 19059154964) (lf 1130525562596212762) (lf 19059154964) (lf 19059154964)) (lf 14698569923) (lf 8523735103) (lf 1008905279020466228)) (node (node (lf 846773498580074636) (lf 101164465717304) (lf 846773498580074636) (lf 846773498580074636)) (lf 123710025162959) (lf 3318163) (lf 1053942376416755766)) (node (lf 1515577) (lf 57731273498697) (lf 9060728952) (lf 119855223881792))) (node (node (node (lf 12147925139) (lf 119855224127578) (lf 12147925139) (lf 12147925139)) (lf 5973286981) (lf 2007267) (lf 1035944469373550632)) (node (node (lf 2885984291) (lf 137999849701414) (lf 2885984291) (lf 2885984291)) (lf 6376071255) (lf 3227927) (lf 963869284357554228)) (node (node (lf 3691421747) (lf 12752126014) (lf 3691421747) (lf 3691421747)) (lf 6913040483) (lf 3309935) (lf 918836586618650682)) (node (lf 1414164371814629402) (lf 66527500509225) (lf 1008892084880932892) (lf 131949851967552))))) (node (node (node (node (node (lf 1597573) (lf 963880279876485192) (lf 1597573) (lf 1597573)) (lf 1126003273486450842) (lf 1080992019110461640) (lf 85770363207708)) (node (node (lf 14295474325) (lf 1080987063925211232) (lf 14295474325) (lf 14295474325)) (lf 15570903236) (lf 2023635) (lf 117655797940264)) (node (node (lf 15235080355) (lf 138001460477994) (lf 15235080355) (lf 15235080355)) (lf 135254830145746) (lf 3490077) (lf 1008905281033994292)) (node (node (lf 12148170915) (lf 15973351534) (lf 12148170915) (lf 12148170915)) (lf 15369789635) (lf 3506547) (lf 8855401027962940342330))) (node (node (node (lf 11074183301) (lf 954875279242330188) (lf 11074183301) (lf 11074183301)) (lf 105015844126878) (lf 16175177963) (lf 819754091852234792)) (node (node (lf 118209782145171) (lf 128651317149802) (lf 118209782145171) (lf 118209782145171)) (lf 8634058123378647646346) (lf 8523800679) (lf 810742499382820908)) (node (node (lf 1026915284114751620) (lf 107763951796292) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1558297154224275530) (lf 3440955) (lf 900819985864589366)) (node (node (lf 101716973625493) (lf 1071978768916922462) (lf 101716973625493) (lf 101716973625493)) (lf 125909316706469) (lf 125353654517800) (lf 1026930672914726976))) (node (node (node (lf 918828892453707914) (lf 8412724220483030745172) (lf 918828892453707914) (lf 918828892453707914)) (lf 55531042086981) (lf 132507192090855) (lf 100063611633704)) (node (node (lf 120409073885339) (lf 16442884116) (lf 120409073885339) (lf 120409073885339)) (lf 1728595) (lf 2056429) (lf 94566456688684)) (node (node (lf 1342104577746755618) (lf 855774098549620772) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 15101305037) (lf 3391829) (lf 954863185017077814)) (node (lf 135802102669479) (lf 135805324288167) (lf 1026937272333533268) (lf 1080980466318344256))) (node (node (node (lf 10403094675) (lf 1035945570495938646) (lf 10403094675) (lf 10403094675)) (lf 8412670172896167502018) (lf 132507124957360) (lf 8456241192)) (node (node (lf 990895282651873428) (lf 2056368) (lf 990895282651873428) (lf 990895282651873428)) (lf 1531272257522516036) (lf 1040481) (lf 98964100087860)) (node (node (lf 11879702695) (lf 84672461881366) (lf 11879702695) (lf 11879702695)) (lf 1008928926708908190) (lf 3506533) (lf 954865381221597242)) (node (lf 66524816023607) (lf 66527500754985) (lf 774704905868115996) (lf 123153758814272)))) (node (node (node (node (lf 1597579) (lf 8855464086054305038408) (lf 1597579) (lf 1597579)) (lf 12685058221) (lf 131957033566408) (lf 918820094346887196)) (node (node (lf 117110136348821) (lf 1035953266674679908) (lf 117110136348821) (lf 117110136348821)) (lf 127556839309448) (lf 2056371) (lf 123153356161064)) (node (node (lf 55528357437477) (lf 1130507972423172152) (lf 55528357437477) (lf 55528357437477)) (lf 135254830145686) (lf 3309867) (lf 1053941277307781172)) (node (node (lf 12282388627) (lf 8560118002699601379364) (lf 12282388627) (lf 12282388627)) (lf 15504007331) (lf 3449251) (lf 981886981401952314))) (node (node (node (lf 1237127) (lf 1026932873280389196) (lf 1237127) (lf 1237127)) (lf 565315) (lf 16175177957) (lf 954862082686615592)) (node (node (lf 12416376969) (lf 2007176) (lf 12416376969) (lf 12416376969)) (lf 182524098199620) (lf 7986667575) (lf 918828887084367916)) (node (node (lf 56628540153895) (lf 104462732165182) (lf 56628540153895) (lf 56628540153895)) (lf 122610379350171) (lf 3211591) (lf 1008906378532094006)) (node (node (lf 9002839869819446395028) (lf 8781695115361749106744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003074085041039229092) (lf 98965375156276) (lf 963882476215304256))) (node (node (node (lf 1695883) (lf 8855464092651374805076) (lf 1695883) (lf 1695883)) (lf 117111747289283) (lf 132507192058031) (lf 102263037575208)) (node (node (lf 6862900449933387776138) (lf 137998775959574) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14430150867) (lf 2007261) (lf 837768494790950964)) (node (node (lf 164929764409380) (lf 909818393589792806) (lf 164929764409380) (lf 164929764409380)) (lf 14832738461) (lf 3539285) (lf 981884782781349942)) (node (lf 135801968320663) (lf 1071984270166999206) (lf 1026943869671735392) (lf 1008923970718318656))) (node (node (node (lf 12013723795) (lf 1026940569861783642) (lf 12013723795) (lf 12013723795)) (lf 8412670172896167501956) (lf 974899) (lf 109959216431144)) (node (node (lf 10671579287) (lf 16845979722) (lf 10671579287) (lf 10671579287)) (lf 117112149942421) (lf 991297) (lf 900818889574252596)) (node (node (lf 16040452263) (lf 999895884366594070) (lf 16040452263) (lf 16040452263)) (lf 794713) (lf 3424615) (lf 1035930175722225722)) (node (lf 66524279119913) (lf 62129454227497) (lf 810733703289798684) (lf 125352782102592)))) (node (node (node (node (lf 7158066364012550996100) (lf 1035937873511891016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35738356244535) (lf 1630363545429098538) (lf 1008892086894460956)) (node (node (lf 152835740327954) (lf 1080989262948466788) (lf 152835740327954) (lf 152835740327954)) (lf 120410282221763) (lf 9224480056518695862450) (lf 125352782102568)) (node (node (lf 125905692565667) (lf 138004279394392) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769431) (lf 3375413) (lf 7527109351664846848054)) (node (node (lf 1482805) (lf 8560172046994641551398) (lf 1482805) (lf 1482805)) (lf 57731139264581) (lf 3187075) (lf 1035930176930496570))) (node (node (node (lf 1155211) (lf 112158642733132) (lf 1155211) (lf 1155211)) (lf 15235326147) (lf 15906676909) (lf 1026919677798285352)) (node (node (lf 12349259924) (lf 138001058431032) (lf 12349259924) (lf 12349259924)) (lf 1062970472097464516) (lf 135805122822326) (lf 94566456229932)) (node (node (lf 819750800901554310) (lf 96767090720790) (lf 819750800901554310) (lf 819750800901554310)) (lf 9224371956933029675210) (lf 3391821) (lf 1080963973643763766)) (node (lf 31339772698647) (lf 1892455) (lf 102263910039610) (lf 112158239719488))) (node (node (node (lf 1695903) (lf 1080980466855444564) (lf 1695903) (lf 1695903)) (lf 125907840344261) (lf 1076488969238724782) (lf 117653516058664)) (node (node (lf 8043618172539877081226) (lf 16845586458) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14698602707) (lf 1810621) (lf 954862082686713908)) (node (node (lf 103915728511117) (lf 855785093665898552) (lf 103915728511117) (lf 103915728511117)) (lf 1576312652513886294) (lf 3473755) (lf 8634112154473037873206)) (node (lf 9076626847213796245654) (lf 1908841) (lf 126453166309478) (lf 117656200593472))) (node (node (node (lf 1220629) (lf 1053962167626055770) (lf 1220629) (lf 1220629)) (lf 179227241136200) (lf 1666396739890462770) (lf 963886874261880872)) (node (node (lf 14966579351) (lf 16443572328) (lf 14966579351) (lf 14966579351)) (lf 1098995421161226388) (lf 3514795) (lf 954862085102796852)) (node (node (lf 16107577518) (lf 10335485978) (lf 16107577518) (lf 16107577518)) (lf 1843422) (lf 3441003) (lf 102263037624378)) (node (lf 34638576050203) (lf 66528037642313) (lf 837755301054070812) (lf 128650914381888)))) (node (node (node (node (lf 13221568645) (lf 1053952272424058952) (lf 13221568645) (lf 13221568645)) (lf 105015911309471) (lf 9224444023324234498250) (lf 1080949680529866780)) (node (node (lf 14429642899) (lf 1080990362460094566) (lf 14429642899) (lf 14429642899)) (lf 129207314768067) (lf 8523817079) (lf 128650914381864)) (node (node (lf 125905692565637) (lf 12349145144) (lf 125905692565637) (lf 125905692565637)) (lf 66526426865737) (lf 3522869) (lf 8412553067204515938358)) (node (node (lf 1387139475112755220) (lf 882809992380973118) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13134550210374361710628) (lf 98965375057960) (lf 1080966173204283450))) (node (node (node (lf 112711552966797) (lf 963886876543598676) (lf 112711552966797) (lf 112711552966797)) (lf 1613893) (lf 69826572574827) (lf 98964502642728)) (node (node (lf 1269787) (lf 138004279656552) (lf 1269787) (lf 1269787)) (lf 14966972619) (lf 13872496543862660726840) (lf 981879284820557868)) (node (node (lf 57728185999399) (lf 15570403432) (lf 57728185999399) (lf 57728185999399)) (lf 14832853205) (lf 3539277) (lf 900819989488533558)) (node (lf 93696104703966975552176150) (lf 131407277777123) (lf 9060679744) (lf 1008922871206674496))) (node (node (node (lf 1543675923) (lf 8412724221582542372950) (lf 1543675923) (lf 1543675923)) (lf 125908377247941) (lf 132507192074417) (lf 126450682822696)) (node (node (lf 86322065875085) (lf 1130534358689366042) (lf 86322065875085) (lf 86322065875085)) (lf 14698569875) (lf 8523604031) (lf 1026919677798383668)) (node (node (lf 1062952877965025444) (lf 909831587729326142) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 123710025162911) (lf 3514795) (lf 1053942376819408950)) (node (lf 35737953558581) (lf 57731273498665) (lf 9329164408) (lf 1026943867054456896))) (node (node (node (lf 14295408787) (lf 8634103170363527299168) (lf 14295408787) (lf 14295408787)) (lf 729161) (lf 2007251) (lf 1080980466318344232)) (node (node (lf 11208532131) (lf 1130507971215212582) (lf 11208532131) (lf 11208532131)) (lf 52232775720983) (lf 3277079) (lf 963869284760207412)) (node (node (lf 3959857203) (lf 13154779204) (lf 3959857203) (lf 3959857203)) (lf 7181475939) (lf 3482023) (lf 954865383637680186)) (node (lf 1414162721943142426) (lf 132506789404901) (lf 1026906483658850332) (lf 8456699968))))))
set_option maxRecDepth 524288 in
private def p17542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1866016801d0069137626e82190e85137e2018034836f239c26f81b711f222b226ec4c309821314391871b05261c5a0dbc4df00ae290c26e891111f61da439a88d1091e120c0ed88ff00ae290c47d83bb1172122c1ea84cb09921304262874f0f2a1d5c06081b70c32243c05880e68e6b015c52188fb012a242419287690e9d137647784df00ae290c241848b07aa123c39a81db11f613743c18a4711f91e0e0dd8a4511a9137626084c509ba07dc52a473589be015c52180f70f0621d448544df8f1a137c45684830f3a123439a891111f6104c3a7832512260c3451847358906137c24583d50f1a22b4247879d03b613140fb87351202234c48a8a1b03761c8239ac78d09be22b424784830f3a076c46787350986120c24688708e6b07dc45584c3098a1cd4459871a8e6b120c24583d50982131446a890508261cd246ac4c1098a06ec46a8791149922ce029848309160f5426484c709821314391872108260a4c482871707720ae415b891b003226f2455c4c1098a22cc4558a571181233e0fb848f0906076c396832514b224623c6c4df091e120c3ce81db120e23f446781bb09bb2434245848307aa1e3426e875a8f3b137c50488ac8f0707dc26084c50f06104c3ce84e112051e0e48c83250f05282647284df1412244448a81f709ba292a504c48309be122c4728a4f07aa13042628a5d11fe23ec1dd84130e9e1e540608a090c31297652388fa8f071e0c47d4a598826240a527c48b0906130426288b3117222ec46081f70826293a26fc8d71486239416188eb11de23d419284c3098a137a43ac90d0916120c1ea878d10e91e463c888d490e30c341b547918826233a3c6ca5912191d3e47f88fb0986122c24184c107aa0eec438472d8e9e1cb22b6c5830ad91e0e26184c503ee13843c84353898613143c8878d06a61e0a26fc1f709be1e42152c03b0549296e26184c1055300ec1544a59877623f252bc1bb14ab104c3914a538062059c02d4a5180b205d2521c48b090613040b58a429207240c48c848b090613042628a4f87aa29361dd8794949724542458483098a0f5450d8798949305c41134a4783ee13042628a4691bf01540ba48ad91b622b446f457b8af609da523c41309ba1e7243cc4e910f1242648980f711a121d62618907121213841928874948b07dc46748f980ae130402a845508ae122c24188f88ed3104c48345838b36160c23b4641843219023a7c4c3098a1d3c10b821b0f211cb626184c50e5a1f7410e876893f7015402889fa9487115c22a88f988be0f423b8c8f908be23ea3a7c4c3098a1d3c10c871a8e6b1cd43b84a4188be114a29ac16b08ad14ae2958534947f05ac23048c58986131446280970072017406a4a1381fe284a51ec4e31131051e0fb8146941713145054a3b8062270a505c0f1141528e62268a37898e118251ac16702e914962cd8524946313242618a308a6314c413a4a3382aa05d2518c37906c1180e30184ef0c39286601b815514311c3e38684e30e1d28be0b38136945b000c00c80ed01a913de27b854c9387059c4fd48db938628b426088da8aa7166c2a94a2d938613043fc49c389de13043afc4e9114d151e2cd85468e6b13042628735145a270a39ac4c10e6a085c10e87f88e6b13043af82190e6928b610d87229457131c23248a589d62292514c17f0331289e03380d691b7138c3fb48d989de229a096c0ef0259037e01c84c3098a019c06f80d4915b236420988da86cb0d944564a2585860d9a511c067140928862f484e30bcd231604b806100be23124fac9f50d8d287e02b822a943b1fdc27187f894370eec4804a0188ee28042b04a198046010250bc03700320102504c4cb0992282250ac5890a6104b601c812c91bb025c50a806111b92856181809a89fb162427e4a1382da00c40e1813694230b9441c4a0f82da075a506c4cb098e058a505c169044d282605580e6940f131426180d38072034a502c0f113e1280e0f98124940316742c049cf8076273a2bac59b0ae904b626284c31401049609280050259071626281c50445280603680d693ff138c31249fd806205b44fdc0ff026d27e6018816d01fe04e24fbc4e313eb13bc35b49f3800e005409149f1898a130c112c03901ad088e1128055044527be26284c102e2115c02b822693db126c12a834b05e504160828107092d13de27b859293d702940eb45198b3614624f4c49d030606b24f3c9d1002d14862ce852093cb126c167834d010e0bd22c2c49b030a02340d6455985960ba22a8c58508ed15262c7854889f313e42a883268a5315642af852893c715144f0c59d0aa10816262820493bf0c4c4eec2c905cd276e001801304d1276608089d6840f1314105820693af1314103457b8a6613fe2bd84fe93ab08240c281aa93a7013c029801693a304040818496917b00ec26088bd139f0afc15449cd88c211a40b589cb8586016a4e4c06b05c1271e1a382b8938b0d1c15e49c3898213143ce49c1805a00d24dfc02d137b0a1401a430f80fa045400b4309861e121c184436591760c9445e436186ca015c1b049bb8242046400b4305860a02da2b1c59b0ac526e61a384d8936f125424380ef01e20752430c29306552126248848707a20f2c0b78136907b20f4424831510c120f618b831d10790b5616982d5002d07ee0c0821703f5) (ReplayFast.packedGroup 6 0x234a46dc46711af235446b84e509d21fea46bc8a909e61ffa46ac4eb09c6234e27787fc91a30dfc1d048cf8072275a464c169045123160158016917b0e3445cc4b3092d22ce0e28435086e0122456c0ef00da02a2455c1830422052243cc04302c508ae0b4822a90eb0d141bc487186fa0e721b9c34906e51f661a284d88f3b0d140d6479585ae0be23c8c067019d1e3616889ec8f0b0b440d64783884e1362137c42f08d1099e133800704dd1dc611982688ed311ec0cc4757892607123a7c55707660aba3a1c33f05a20bd239ac18513ad1cb62a38563073611c41734729823a06c238dc40505551c5e25a81d48d7b0b3c0d9459d89220bfc155802b046a09a22cdc2cf05e916660c181ae8b2f097c0e2458f896a02940ea414b870a052a2c4c4b5014a0c2a2c3c389070e005a2c2c2d1058916060b9805a8aff082c26c457d811e06c206dc07901b515e61bf841a8ae70b2c19545718006048a2b7c34105e515b62b683bc8ad700940214565854a0aa411989c48abf0e2c0a5455d8032010a2adc0ef00da033a2a8c01f137d153616b833d06b20b12285c4290a15038e1c980e28a8713542304541869a136229ec347056d14ee27d8555064d14de0c1812c885705a40ba41f788560bda0b5c16b02e9030e0fb80c28a6308a40c589d68a5f10cc0b2450f81f2143a296c38b05ed147e16789ec8a2b112402d4513805609a2287c1711395142e1c282f6888b109c17b436586ca1112284c34b09b108de117827482c310b40af415d82c213540ae41d982e208a20adc237046a125a072c15b01c907460e8848903b10c3e044830e89bf00b426f4507898622f227dc58f0aa113862c7856e89bb166c29b447b8a5a147a23bc52d0a291166296850a884b14b428444238abe1532210c55f0a79107e2af8506882715fc2bc43b58afe15c21d9c57f0a750ec62bf85648677167419d43af8b3a15ca1d6c59d0ad50d962ae857c86af161c23b433b8b0211da030c061012d0ce60188a2e866f08242c242a180760a82024c0370091011601b804485ff12641d741af893a06ba0d8c49d036104de0188136854700ec15142a780760a9a17dc4c1084104ee018813a827300c409c413d806204f2101c4c504050bd624d82f485f3130c19c42f789821092179c4c306750b162618336815300bc0544043806e010a020c0370081011e01b8046855712641d6424989320ed2100c4990761071624c83b28377126c17d41b389360bda0d6c49b05e506ae24d82f882b31304211414b8982107a0a4c49d0359051e24e81b2825b12740d540fd898a0802068c03901a1033e01c80ce81ab00e406a4035852200d207dc49d13a903960ac84d881c70e4400b40df8afe144a028c0e509ae038a01ac0d71416035c2628223098a035c0b48483091e00d40eb80f5044d00d626280d702d2089c028804b038a132c264848f0916131c24680df118600645198035016204240738075002e010c12482b681bf03ec06b84c502d2089c07c84c309820d9406f40fb898a035c0b4822700ae23942098a4311f5037e43c87d881af239c47581bb0062051c09684cb091e120c26380d703aa28d44e180de81af051c0dd803101ae28bc00889f101e6236c45880050162131401c84c301aa00544e188ef02ce03ec07e817681f7132c26480ed090604b4246830b08f60bd401880350916131c29788cd050e0ebc13688e5007e23d42648375098a23cc17f836d0f0a051435e40d791de06ec0b388b1028e1374018817708b228d40a580b1036a04b426484c30906131c246837901ae118426f8139061a233407d83610e361574287857d01fa0524486890b09c2111207ec4c708c20f5c47284130ee1035e458814709ba06ec0188167146a052c058803504f206d4096852f050e230c06b8a33119a1c6c472855d0a1e052407e88e281af130c2648379090604b4246830d06c214bc0b3817708b211ec17a8a350072122c26384c1118628cc1d780d700ae115c1db88cd055600fc136822d0a6216242a1855b11e623d417f836d06ae0a4c16242ab8086231415584fb0b2e150416288f306da23d206bc0390986131450380d7007e004c13641bb91d6051c096848f0906076c45885990e2e06ec245848f02121cb426384610e511cb601684dd006a04b401c848b091a0a1405b823d00ce005a26ec01b09b91ca609684cb098e037c0bc41bb9162236c09684c9098e00743948461137e0adc0dd88ee8e5300e426184c502ee1cd402a8a2689bb00e426584c90986131451641bb8e5a1e4414981bb09b91c5e45880b1099611ec24787171162132405880390996131c00e873508c226fc15b874302ea011402a87288e8705544614735899613240bb817900aa0554394c0ed140d1c8e2028460837706ec47e841312091c6e280809700be23222ccc16b028e04b4247848303b6132c26385990e3605d406fc16501be02da26ec4dd0e511c6e45884cb08f6123c0588717836207d22ccc16b1466230a0a3c14711ad14be0b384c1078a2902286c0ff024d0c96051830c828f239c47588ef028e297447241b782ce05da0a3c8eb11de06dc0b384c1064a0b0c22b83b708aa10ec0ba814b11ca1dc41188281118609d4519852f11c6166407e850d028d0d4e2958274864b23ac47784c906ea120c24688e511ea07dc192830706a5)) (q (ReplayFast.packedGroup 6 0x264c26d84148bf3183c27485f88bdf14fc54845eb8bde13a42f5453f8686083454040dd81ba2362212c23914110376063823b01b9107e36384e70d81066e1ff8ad9079e119c5338a3a81bb15e4063829113ee109406e84e703360cf420f8ae71105107e273882a8337031c2bc8425052227dc29f8ade81bb109414880c70af227dc03c8af109ae0cc44eb817b031620dc573875515e6066c28e841f01b92bce0f0869695e3109414880c70af227dc41b853f95ce14e61b887de884b031c2bc829113ee109427480c70d69109606386c681b701e415785390a7e152421282eb01b60b1c05f82f893ef13bc27189f70f721fbc573c113048e2b9a11dc23b0ffa0a8a11dc015000e08ea3fec0590ff92bbe1c084430829067623d819c949f226c27388828ffb05d43fe423b847608cc5274aed838a0bfc202826895af008c02140c7952a0d0446c80c7156e15e456b849915da01e4570cae1152313bc5484aed95de2b7c57884e90fda091c57681110cc92bc644d824715da04443524aef89de138c3dc87ef048e2bac576ca6d08eb159c2b4847b084611d40ce4aeb8222199a23ac47505d52ba625187d695cf29b4572c9cb055d0dbe27a84e70c0e1ee403c824706dd2b8e0f086648fc313b43f0436f86de0bb2570c62109d2181256fc7b709d220da56ec1ed03de198256dc1ef0ca52b661c183ff05fd18b60f8862c95af0cf42bf4ad5867a0dc2569c24713b92b4625883ca959f13140c588bc95370a1c00f828c818f0d0c0638a9a86830d04562453181a214c210fc18b043e03f2566c17108c915fe262857e95970ff41f2869095930d541934ac780ae08a2562c371156d2b0e56184e909c61f6a561c7dd09de21f20ffc52903fd2b0650e8ab6952b2afc2748a94957f1f2c2778858943b0d1c1b848d9943a13a446c4ab7956e2af62768abb89de138c3f34ab7956e13a455cc4f511152ade3ff84e70fc915e62bc8ab589de2a222bcc71309d21b9a209c4130af12ace003812895630b6400b4aaf814a0c22556c2eb1557108c2b34aa985b6005a553c25712252a96077806d01a12a8e2c685190a8e066c23a82e8954307ac0ef8648902b10fc2218814953f005c0c98a9d85b6125a498c281126115ce165857313c60b9a548c4e30c0d22260f581ed0d3d221623c84d88ffb0b0423247df8fbe13a427a88848fbf1fbc27387de8fc713a427787a08f7f1efc27484f510951efe3df84e70f951e1e10c8786883713ec2bb841a89e313c427984f5111113c627884e709ca1f8a278c7fd09e21f9a383ca910e0e13a436e481b848a277a409c81310352a6e17c847f098615fa54cc263023e0712452c8a509ca138c45148a5914a229a3f0c4ef0fc1222644484e90fc5182e18d831d0c15291652282ec952f13d43e58a9589c61f22549c4e30fdd2a4627a84e70dd12a3e18e83110df92a3618d831d0ddd2a2e3738a8989c61ba2503c49b140d0d3e2188468807f0d3c01f41d981f20762543c4c3098a035400984c101a6015c15480f101ad29f60c28a7c829710a40a5433381e60cca52ec3c114b92456107891493ab02144ea4a8580322702541c4d509a62a0606382f9092a275a53fc4d306e129f610480fc8b670f7c2d94a7b82ce04f253cc011000604a253bc0ff027529d61c2842905fd29ce24a81d694e30b0c07c836694df009c0494a6d848e2342535c34505e90fde25584a3095222821f6c3ed07ed29a64098819087a207a409c441087e204a533c4b307060f2a498c27f12610fee1fb881107f219a21fbc3fb07ee1a52199c0730665299616882f894c703cc3c84a61892e056c52fc38f002d114e0ba843302ed014e1a4821300a51146228805908a52976242847d091612440828a5982ce04e2020c0250081295e1a581aa94ab0b2c1734a4f82460712526c2e1092d13de27b84be949712440d5492184f62482523c03109620f420fdc14503f529162a7847b033d13de27b82e69177067c48383a280a710cc26c4009805a22d40298031005a002452d8035806a22ea521c38305fd2906248848506190f4e207840d070607121e7c3d3090a0f3a01fc439007e0af2519c111145128c621782aa945f0df41cd4a2d886e13623b4c76910e109f63ab812c84e70e0c1e842038416080a117c22f04fa09ca513c2b1143708cc150433386660892505c105026d282611d8496883b0b0420e823b0545155e20985568b2b0ebc28b43978a2e11ec19d8595072e12fa503c2cf13e312d424b49ed848a23d61bf839a88db11b423788f493ab07cc45549138706244a4e5c4210acd1dc617f82ab00561dc24e1c38505f526fe0c48081036126f6126825d002d257e087815092370094024452d807614b248cc37f073a1da63b48568922b00dc21b811d02c9244e20082aa9223043c1d1490d801a04da1abc3571217108c1734909873a241e1d8851a920b05f40cd490389620c32480c3450b3523fe08788fd86fe0e7247dc4930361174627684e30ba123e614983268b6f00ec01c833f0b6d23d617488f3833611ec2a745b785a20bca1dfc3bf092d16d62e084e90bbd16ce0878870844308842db88f30b6a08642d9422180960134110803712751496292852291e7085c10e85c48b7713bc27185c48b6f16dc27485ba91df059c475c0ff02712396156895e91c713bc3fa48d389d6) (ReplayFast.packedGroup 6 0x2bc438046db81fe27aa32cc6db03de19623d2c18311791d9e27787668b2b112c17d414d828a053220bcb25062a0c7c3d2410d828a04342ca8416841b13141068ac8969b021c3a14b4b84e221b25a3c42f168d2bb621781c500522bb25a4c03b16952bb62178b4915d9288e026817487cb0ff41f2869c8ae3111c17d4225830a0522074c0110ae1002600480e901da00e41128067144600a406b8b4b8466005a153c2a7070e2d2611981c4968f001400a8aec940b10bc230431b89c60c6a112c0150022130c1128a0500ae27c652d80d6937712644f88499153a26ea5a2c69b03d61c2a5a1c0a513d61c5c5a0c16d02712cf60b88456965b2cf43634ae38f42085c3b14ac5870a10bc17b49f1830627c2550c1f103ce192217cc34305be031417c8a8195c60bca17cc34315420be415180c513a5185e5858617108520b6259818d092d2066596882c8e2b086438a462b83da18aa338c81907ce19c2321c777028a1fe2320ca810c82190a37ec6fd11131a1c0f587d48e1b222438646318c621b6436bc1ef0cad18be56286d703e218ba086c10d14512cfe0eb8071092d2cf645381450f412a7625a8a9c966f061c0c48016831b063459b4b3b86be0dd259cc379156d2cde0c780169503086c10e864a93df05bc09c49bf93de035a318c1ed0c6120b63ba821d0e711b764df81b1030e005a31ac6dd0c69202e540882d0d4a07ac3ff4321896a0b6c0c7849686370c6c4058320966b028405a4b3386922ada597cb2f0f9127ae25a89ea96630c7438c431b904a216418d888a90170c7c18e880a8ecf1ffc3d5831f0f951cae3b3821d0e552cbe34081eb0ded2cb610d82190e492cae07b81d0965301a40358496958310b426084d895032a043894aa186860b123f2c63f1542199a36ecac10fca07bc32d46358e0a18d40f886dc964f1a840f587fa90cf128443341df8c4e077a365c42d0426130456441df83be1b2c37381e50c792b261a484d88c4f2b2431349cf8f560c643eb4295938e159414a89ce964b1e8c18c87ba96471ce427487629643044c08886228cdb0fc41f983eb0cd92c7e2c684be963b100c1434b0582fa2c1258dc3f30cc51f3616582c90f992c661238ade962f1ad427486c6962b2094589c4e90f512c4655b8b0f86920de2586c10f0d492c2e16582cd107d155e2ab886094bf0e3452f41e3894a078a43fc87f002d2bc63ed81eb0d11264e11f89928e0f1c1c2b0439985b222f21cbcaf10ac1078e0be81e306760d5c1cb858b03320e6425f468d87b60fcc3464b098ac6151c47e8b0905d1183e089860e95572aac53644f989f215824f6c29313d9183e30786a6961301dc08581b0829f053c583c4770ad12c160898918960704bc1de4b018aae105257fc2eb155623d2438c3dd10e12bf61238a5515f72aac1d146c3848e1b0a505c16f141526ee16c89ba95f30b6411e4af7857e0a9257ac2d9092d2bce4f0832895e3278437645f982fa04342fc4ae7937a0aaa0e1c1c301f92b8e15f82a295b309044ef471b885e1c6a546c42f15b122e6217824890970ecc2a54573852615ca376c2cb10c11b26002801504d118a624c83831171189e31381e703d218a2313c62703e21b22190c84b06422012375c6eb0dde1c1418d86f68dd71bb454683210dd51bb6376831f0de928fe56481df947e077c5714ac983da07bc0f18642958b07b40f78654958307b40f5868e954f298407e4a83893e1294250875a95031ba40f8863e94ff00e4102498d86da2632530c1910326005a075c039006e03aa51fc64703d61ce2510c1f50165264e1a6899294130b3c0d649f7886a2a9a4f6c2cd1591272e11982a69327021c0dd490b886615fa444c8890fed23ce058828c8f0b0cfc3c248d182ce118a44ac25f035921fe259838f092d18c60f88630843f062c10f806713ad031e0638ab710b70d141b84835892603f2416c1ed03de199a415c23f03551ff619f82d1035a1d0c3e7c233005209aa3dac42f07060ffc15547b18962125a396c909033d15de2598a6089c315dc27083bc8d8723d448585668d83135c1a480d113ad189612386248c2f0b2442d460389da13bc18a87ce8bfb091c2b940c7818e134c56245f983c20662063c0c7156e0dcc5704539913613a43f64531848e1cb2063cac1018d087e0c589d7043e034220fc1ed0cb9031e06c80c7054a0a9c02c805700261ff41b7c20b01b703442988204818f031c06d8a7f0f7d036e063829115060dbc301843109a61c3c20f80db106a13a43da441f885e22542738a7f10fd0dbe0638a830bf2107c36085390226091c53686250ace108c1b784e909ce29fc2fe436f886229fc1b786168c432a4431042ed91e60bb229cc0c7085e134c29c46c1818e1b0427484e70d851c1e164833a8d8710c453f87b08d8310c453f882d09ea1ee2312c07908ea234229fc4ef0f71107e063843309a614fc2718371083d14fe219853f0d6d183e08886248a7f10cc26984f50a7d17e60638a7f0e0d17be0be81988bd728fc23445358a6a11a21a0c4b303ad031e1a080c68a7f0dc436144db87e227b21d7c40308c108ee15789cb0741036e12380da82570abc4e588f481bb008c02440c7952a14fc06e8603018e08ec063853f01ba17ac2f78a21052217e431084e90bfe0dfc08982470ffa29b41518561002a001c11983af0256))) (q (q (ReplayFast.packedGroup 6 0x1eea076c015020e2d1c136402f915e03b401780af118e23c438288ca805f23a4076849d1746231c01788f081db133c23c8481093a11fc05880ab06f223a447881df03ae200c470830d01d9200e00e86038932127407f8128805f00bc31a44e789ce202a017c49b093a00bc3018311165d1efe0028042862f091c1648afe81db0c5c26880ec8e0b0c0401746f7805609b2347c0290125173601b86fb02c9133604f830c862f126c24e84cd0b9a0c4418b86f68b9b133424e87050b99133624c84cd0b9a0c5444181110d1d133624c849b06220c5c2664705862a1c123d8c20701e203f2069c0f3065e034a38ec21904361c7238ac21b0e291e2e3a38781042e1f2a3c3c78b0e96085c3eb4767803e270239ac77104cd1c2e2dd85b48b330b3c3d840eb811e08441a680ea85d307cc2cc42bb85920c54174425f886a0d2c12f82ba8df7000400681288deb0a4c58083268a5b10b429646f38912124c1e546eb8072062c10346d7867a0bca346c46708a61182345c0390d0b082c102467f8072082439a467d886a0aaa33dc34b04be292c2cb456f80260b742b78b93058919e6105816913ae03c402d46778076142a30ac20b0c17010c0b2460989a61182301c317005d176e27587d28bab091c47a45cf82a22c1c1d045cb8ca20fc432e45a989c61f5a268c88903da1b5a076c49b093a03b437944cd90a2044434040ed951e1bea017c077005e02f424e80ed03e90b9608885e281db01dc01780b5014a03b4172831d09ea1f52172c077005e02d405280ed099e0de4301886281db01dc01780b5017a2e8c076849b152d03b624d849d0b9620e2017c02f17461332017c077099e134417280ed005e23dc14288ec81db2a1407683790936127437580790c16185418f85a88b9b126424d849d108e19e408886f48b930df42e3ca01073516a640180790c1116961bc84f08b47138c3b344cd89361efa23ec4e910d900be267802f08fa1334343831d06f21a12266c4cd10da2e8c2738862899b133c24c831d07e60de442f447d893619dc41f402f8b46169423e831d099e0de41eb84990d1600bc346447d8b4a168c1eb80770932127431e85ab0b5201e42f1847d07b2171c23c84cd08fe2734183447d87ae00be23e847908fe0c3418383cb07a2028c01745a58b4a0f5c2d183df07e60fbc03b8479099a127423f85cd0bd611842e485d70e16175403c861b0b8e016c16183068b931334230847d148e11342e445cd87ae126423e847908fe176c1ec830d060e0f2c1e880a501460b0c0b7890c8b8f11e423f80a30b8e0c2a2e4c47d08f211fc18683cb07a2029405185c88b9702940fa45c9889e24322d2c5a50b9100be161816f005d172624c84cf06f2293a2e3c4cd0f0e03cc4e645a58b460c741fc847f08f20c1c18683d70b4900be01780a51219169607b802f099e126426683791102173c4e645a387ae126423e8479093611fc2d185a50b9221442e383e707f2213441d884e8b4b0f5c23e8479093611fc1ef83f307de214c2e585cd1076215a2d1c3d7093211f423c849b08fe168c33d85a50d020fac1ed867f0cfa20ee18683cb060e03dc161844f00b519de24c849b10760fcc33b4ba3899e0de2581c4ad16052e865c78a7b08c5150624d82130a812e7e08881e102fa24625cec02100912a7621b811d1485225621b82fe8fe30d2c44a476f953a005a2bbc18d0aed1ace35987f1028a1dba5a7c2cf169d2e6e24d84c3067e13625ccc33d069203425cbc4d309ae058a00cc01900892df64f8823301ad13e6165837f048e0e6c14984f891f324041a280290359225e16688f88ae30e2c2b8488d886a09220d5c34d0355157e223855e8f0f134426780e68e671fd43b7821d0e651a66256812f16f91a461a581ba87c31f4c3c3886a87b30f8444b86950d420f6434d43e1911a1a6434983e10d211a661ed83eb0d3122361f383f307f2223244bcb97112e0f8c4474b9787be0fbc44f4b9587ea225a486c90d00b504f609e8139038e041213ac2bf143508c6118827483fb06040fe4b9381e6033a5c8c01d0252048c21b82aa931b26344c54a5d94ba23bc0e249c38852270a5c7c16f0279241603c8904971b04cc0914b8b966e005c03e8148968708240d846db83e6060c36d8b42971302340d948ab811e22aa04cc099037d2e1e15f82a08f4b12743d24b4383e62d0a294c52906511f963f28b8703c207ac39d4b878dd207943664b85860208ba532c33f14c9018e1c58b7480bf018c02f82e89707096438d4b8182fe0cea5bfc17b06752df60c0821703792dee2598b530926076a5bcc20b01f92dde41a8b75885a0bea5b9c42f16e309644894565854a10c42b24b6f8252049c5b6c20f030607cc0a44571884e15c25b5c34706f12a6621c8a988b2f10d42cb4b69841605825a8c43716a10896104822493cf00744f34b678a960ec44884b65841e13625b1c02904d114d629a8460857700dc01d82ba96c3029c1864a9d831a2a725afc487091201d2592cb250f912d763fa83810ff12d6e249848503a92d660e980a1044d2d5e16582ea96ab03e41134b5389660f425a8c389022e0bfa571cae30ffd2d3e25a80a506192bd61c48b4690cf12d457a43f787ee219a592c7a906261f52315cb2503e218aa592c6d303de194256dc4e310151bc637881eb0ce51b5656d86d48e03) (ReplayFast.packedGroup 6 0xa143858011013a0f2425981b5076e01b413c860301fe14340948b6f041e06940f989d5004e10fc0ea822d150e143c0b788dd119905be1a98502813b12cc07f8a6707961434094838d041e2cc2008c28501fe04dc0b7801113fa0074286888700da28ec49f828508ce00b442489030ebe26044b481c712f9004603680ff050a00b4424813702de016402a8a3b127e1c2c4de8981050a270c12c8257049a004418089688023119c481809d00220dac1b9831110c6116c1b689a690c72aec431409d88ce157404e845b12a9027643584e310d101b6142893f0e1603fc00e802d015602bc036809d147604dc53b884900aa01640b784670de60f841d38259146a2b444c086d70ebe0c4236bc3770dae0daa1f0c0ff0a1a04a41078148813b2dbc04e89bc838f0c041f0418f826e05bc46d40738c0603fc5b780b7074e0eac12b818f137a071c03984970982130c4e580d68ff7284c05b47eb8fd62c6c3fd406d8e1603fc00e802d015e01b44de850d0252083c4f48149026e29dc4c2c16f0de524fe49f8984976b0b0c1b54a358466095c4e182a2806300c41608a5a927f28d40aa893e806300ec16082a1031e00c25d9c24d007226f4039882c8af70c042bd4b7583e602da4e4c06b00fa18a4094488781fe0074016868b041629f4553812900260e1c21b8a0f1381215e17789c88ad729bc34781c4856b0ad42b5483d90720b045ba4311907a221c434831110ad00c60188017027204dc16f862880eb0b7c03a439f86fa04441cf4a6387220e4c0454509893614222c2c0c70b09014603d8050914f2094189886c887f125c0a4806b07850cce21f88a680830d1c0204249886e10141248b511379034e1998a6301a60bd215bc48909260f32020c2b900820ada2abc2cd0182155a5d8c45f13852ebe26a8a8d07fe054c2344bad8582286a1cfc3df073d28ce0f58a32930f03044c34bab930e149629282f8975314a455b4ba78a522af23bdc7150ef5290e2008a4296cb0b041504acd89d213bc3b145dd89d213bc2ee4845844e05a45664703908a01e4381424984920aaa573c013000e024a3d3c3f307fa1e9a124c587023e0922507cb5115cd07f606082cb03f914a626b837883fb14a40fe484d896a21320b9c17308c921361868781909a05b453946d1809a063450746cf96ca138c36780790efd17de36885f700f21e025d2c73b09c61ce25c9c9db0d1d283e25a8a0f0e0920662718818971f0b3c3ce4b6589c617d259fc8191151261e10b81fc8ebf116c4c3474b892609ea0c7c493031e2b9a316c1ed0c591cbe04f8a4082bb15ac0ae471f8e3e1cba067c0cf05e51a66252849f0e9516663af87f6811701fc04580168aef02742bb43bd894e0ef22b7c49b0b310a5e14b856e85f3079434c401180220be2004c4c5001128b62178a2c915f12c4457453d886214f2117c2fd045d161619f85848abf109c2af48f9859e23e251bc403146d279e01689e69597063c59f42f980060be2004c4cb0011183e0cb860e8d830cf43604595884e16521fbc49f07ed0cbe1f88aca8563009411982b104d50386079806701c20cba539c48714e52d1e217844d033500fe142803e968702342cd46e3827223bc1c482fe82a310bc37140df81be054259dc08b04b606ca22ac2c308a92b7625882cf060d228e21c857e8fb30df4581470d89361f62371c40508d118ee11f87b488831c3456e863b03e21b8a21fc43f113e110c451443f887e110444e48a7914222a421e88a6966307cc5c5808913d10ef61c0844307792c1e3e580790c0d2c0612b871a86970d2c0d64aef86b20dda074c0e914dd09ee0ea81d702da09ea2abc2930aae1052571c0c103f92ac61be88ca9377060c4dd476d88521db254bc1810b052a3e4f485370112143252bc0f706d1293e07184448d47138c3514a4b89ca1a9222ec45d09b1217e1e28b8e8ed30f6c3b440d5857e217a067c0cf01aa03cc1624a4580f22912523c40514e928b620282fe843b085c10e87aa944f091c57f4a0180d62ac243fc1830f4a21fa486c06701a11cb608883f30e591b7626984d70dba1d5e3ab81b091ef127459b89f1092d23c617b81650582289a476c0110006049a474c42d04160592470c43113711e0e26087828a2b111c031444b88961452465c247073509861308a56918f060c0f98089035d163e0c181f30b1d039e10980e6918b02944408133026a222401382d9061922260c181f30b1e14dc07d822709ae2cea013c1f3004e2222457c38d0795009e013801d0171222600b807d16dd220e17f84d50a6d22060c181f313d51ca6107872890bf08cc154484f886611a2426c487092a0752423c49914591386577838109c11fc616787f08dbb094c13282f10db91a4624e8b6484ab0954348483f886e07122bec2110af920ee18a8ad2907310b417b4803892612140e947b1830a2d0a197c32f01a11eb621784648f3328ec0b2427b820a04e211bc27b046d1db61c281c48ed7083c4f4475b805a016a1e1c15b11890efe1e183be8eab0ddc55b47338e661e6410b875a8e5f1d543f782170f251c7e38f8731043a1db238fc21b04321c7a390c73304360864390471d90322b8a18ec819063a086438e821b16610c76395831d0e5e08743b5471784161ec2373c7c90c0a01e43734705831a1c5a267c2cd0de911e63de87ad112e)) (q (ReplayFast.packedGroup 6 0x25412443ef812a1b421f6c0950aed0fa604a8a0e87c3025459843c7812a293a1e1c09511890f0604a8a00876f025452f43ab812a1b721d3c09510fd0dce04a844a86db02541e14363812a1c121abc0950cf10d4e04a882c869702542c34343812a2a7a19ac095154d0cb604a8b8a864702545a44321812a26ea18ec095166d063604a818c86230254530430f812a26f2186c0950b010c0e04a850e860302544e642df812a0c3a02dc09500b5005e04a801685ab025416a42dd812a212204bc49d012d0b665798560856710e434842978a622c7a13bc0c1175500fe2d9810f007e15a2127c3f307b619aa0fcc3e70cd101ae1bf82930596091c0358ad306ae152c0fc841284730a442fe4237906a20e2118c0491236008c3b640e3812a038a117c4311389080e127834a811f023c2be8495035506de21d86f4836b0f7c517414d892a29aa06cc33d0f05030e19182a0812b177404a40a988661a4204ac0950b85026e18a89dc812f0824470409589c616fa042c085012a223c1fa8816812b0fa41ef8810810b19bc34a83dd0d3501862498489091e12541e88a0b0de501761c480ff05fd00fe23b814c805b00b433683fb101e0ff4349402d805a20845ca86a0805b0fb41fd83ef0cdd004627185e8801300744e080d900220d441bb8009080613c2004c03f0022002407f8a5914ee06d4181809b0a062604101897e8023036400880b1007e002400e80ff005a01741e3840108060f0409481b70352069404a82790c0603fc0308137009a015402c807b013a0dac4c14061810a0edc0da88e7092e030c04b806104ee08c411b83011369025e01c89b7013a2432030c53309fe01844ba405d802202c453b803f012a03fc09c884d0f02016402a804d036a2d0452c8009003a017404b837706d60cd44ba80610a0614ac4c08b8512fd025e1b4898280bb02c404a8b5b036a00b411e801700ba019c36b809706d2140c29580a91349080e295822e831f012c33f822681cb12d41868a41091a1254073401180120a1c07f801114ee00745b7840511ad02a65c289a280d70a4c2fe4011802203fc00480a900d6080c0c7801101fe0024054806b142600fc04a80e4845b1f543ff83550fb5080e0f98a3a8343128c34c40a9803a03fc2008b6f0151039e433876e8153004407f801d080204a40d083c1078e284c01f80950012180c0168a3b026e27ec53e804d00b201ec054809d06d60ddc101830101ce26344b28a11133d080e1e38011142627ec07f813700b200b400e803f012a013403d8603080204a40d083c1013a0dac51d8a7d0406039c4c54011803a004426f88d684070c0c4d2416f89d6198a073c8190f0d004600480ff003a01ac0088183130a04da072c4b300dd00fe01f80d980120a1a062c08b036501be0c181f303a901b616687bc807f03fc01f813900b201540268a77003a180c016806d16de0e94202806f039e072c052809d06d60ddc278406f807e03fc52c896880db03fc01f8a59015625a201fc0ff003a137c2008129007e01b403784f0818700ec0138b3080df27545b5855d126901b601f801d080203fc09483c1078e0024301802d147604dc4fe8a7d009a015402c807b015201b40d280c3013a00c4037409d89860272036c02d003a03fc0048401025204dc02680a9007e01ec4fe8a7d147601b4061c35106ee25b44b5836d063a1e2c3c38315111502a616a8b8880db00b400e80ff007e04dc026807b00b201540548031015203fc09b8059009a27f400e8401025229f451d803f07820f1c016833d00da018c47b82970aba24da054c02d003a03fc01f8137009a01ec02c80551476100409483c1078e180c03784c3016e068404ec49700c70b7c031407b92060b64554406f86c625ba036c0ff026e013400e8401025200fc28683c1078e180c0168343098602dc07381a1018a125c031c2dd002d00fe07f801d080204a428683c507820f1c0048603005a02ac0578b6f044a0f8451d8137044212540378b3700c6015402c80a915f20c1c036807b007e0a94196833501cd01ee247855d05660392039c0730ea619140f8873080e701cc34a81e50fd901ce0f481e70cb901b65cb8b3880d7007409483831721009e11c87a480230f840a484d51225002607f802d050a24fc385800914ee27bc52c846707b226f400e83a70c062d0409c805904b2095c51a805500da0044013403186d60dda013cb7d06420a14233802700d61b5c27840278ebe0a14233801d16ea048c013855d172e1692013c0e706920c444c0401180ce01ca004c06d050a1c2c13c80ff003a00b40088135013a009c12683ab04ae26f4018816f024600240aa855d0a1601ec06187fb00e5030e03d80d900ba00b400e870b013a04d40da83b70ff611a422a82030a0a25a4116897b1316030c4bb4203942a13f41188277012e25c417e8972838f178c0f5860480eb2c9c38840518de21eda004c01d01fe00b4142870b0022027401383c90c0601445d984c900122a1a028c02d003a03fc008870b004e09340c689bd00da014405b88c31391014607f802d0e16009c4de805100220964036801d049a06340b7812300ba06d41db82790162284c03a820315c224f449d822d1266071c367821909c61b9a0e3c933038e17da116c57b012d071e49987030182259a0b7c1f300fa02da013c02d003a) (ReplayFast.packedGroup 6 0x18405180c91206016c04f844f076e2b42051c49d00c20b7408a81b111e604b2049c011174e10cc1ba80130e160f5c04982490006028c29a42db8e421cca051cb510aca27dc19c8878812700445d3801303ea0cbc1eb838f0192028c16d82dd061200140498304871f10cc38583d7061a016c2278ad1071e116a23cc4790f8914ce249818703120f6e187871a80230f5c00883db04de10bc2e543db80220cba1b4c36907b60fcc32f44558596115225dc7950ab60c22192c14904b7096c125831c858b190c35b4011802209365878abc81eb03e407a8308819312c4192401180261c2c2c08011058a0dd43da825d049a0c742178a8d023215745a384bb0412275c06680c906d61d5225dc3750b0227dc38584e30f6a246c5a3842f07ae11a42f588df0eb613bc46c87770d6e051448e44b99542199c0f4873a87d303042b9421780261c7c25c83f30af60fa410b86488973004c32083f30e3d0fa632783f30f25079e0f481e70c950bb61f48a94824713bc06fc4e30e7500461ba83d70b022dcc3da8a8d047e0974085812301fe159400980df13fe12e40f4801109c61a9a008c01109c61aea008c01102fa0bb225cc4e30d55037e29984bb09c612e42d286f90dfe277406f854a8b4b17e406f851a8977004c27184bb09721d1c2f98a450d99159625882728a67138c25d84b90bca18fc52286828a27056c136441b8302106a286c84b055d0bb625c82ec8a1314340af42ed80f20bb2240c08d0f610ff616b874287cb10e428443758b7e0ff427e42c5951a04643da870b070612641eb84b106ea0b141f2822316fa125c16d836c87cb131454687b500560e0c24c84b107c90fa62bc8a4515c10f9e4708ab6819f0cf406743e582b60d0a1e8c4e309da1d420b1c20b0866131438b815f02c612040298ad686eb12741eb806083ab094433e407180e2075217fc2db0a25004e00988d485730e1c1c48080842310dc1f4407b83e6220a009c1c900f60f5c00984b3151a14ac2e141cb84222b220e4c4e30b4a0f9c47140b985aa022c5354013957a21d403d8b11157a0f5c009804107ca01ec21783d70b3a1ed41c18a9d17260bfc3b8807b07ae299c54684b304e6002424c870b0172072418188bd09920dd205cc4b304e6035c31481c1039602e2020c42f093214cc1a7834700820ae4160853514ea054c3c142b9938e26fc0ab88e0808314cc24c87b5151a11345d7825111c20ae44f8401380f62c4455e83e509321c2c1eb84b30f6a2a340158041002608d411989f304e60e9c00480d7085622d2020c7b5151a00ac1c184b3085e126438583d707a20bfc0c681330a660d3c020809d088e113450c85648b97294429a45c387ae0a322bbc9ef05f5157638583d7061e0d2c15545318892286a297c13913de2342295c00904e5144e25a8b6085ff10bc518851305fd143656b816287cb138c1f28670857310bc26284c914b6211413782b902aa237a282c3810de90a3e2778a928033246c00c828e812f131404b446389c61fd220fc7430a1a1e121f6c33d09b10f3638583d708660c3423443c9883e18da1b4c7e907ce19721a9c015000e049a127c24f06a501ee03d832f865e138c1a9436194ca0afc16b43538d2e0f9c448432f89c6093e1ed83f30d3907e6197824f065e07e216bc2d1067e019e067806705e50b1622683ca856f124416241db8936125c26482f48107126c26182d1092d01ee03d85310a0a2d3c041836901f20adc07c82d703b50a2e01a88b483b70f5c38581db146e126c25983cf079a1d6c248838f071a0a3c59d83ed011602d20edc4b30e160f5c09a8169079a118c2bb40838a6201ec2828b4f0e160f5c1b48083089a076c07b887516f60a2c1b0813307920b54261835281070f5c16b8082851700cc12d828a86d30ddc15a435389361c2c1eb82871536092c1a942b7889a076a15ac7df09de13b41f9865a80f70adc3aa85050a6201ec1b4844d03b62adc1eb8529161e0de4143828d09a60ad400484690a5e237a1b4c505056e0b5e09a83d70d190ade3aa82b701f20f5c2828531079e01ec0ed42b787ae141429883cf0eaa01ec0ed80f716f5076e1b4850f06d5020e1e782b703b618241bc407b89661c2c1eb80a50a562abc4818a4105b60b5c2ae8b5314e22894099858f00f600cc59a828b01061a3a0edc4b314ae076a1dbc3b7041e046c0d880210a5d16fe27185a589de199a2c3c2930f5d160627184ef0af7199c1f987ee8a6313bc2984081812202022bbc38f09220e3404582f488b7057c22d81628abb12441e5453388621182298c7a70b95118e269846284d723e41358b8e879f11341e745058a0a0fcc1f586a28a57029438583d7120612445578b5306be0d7409a805a8103020400b450f867a0de2286c24b011514162758a3c85bf083c0c18b6d03e60b7c096450384162dda27fcb1509fb138c27787aa89bf02343a142b3868e0aca10ec4df0e4e137c10e876489bf1dec10b87150e7d128e0c081ff828a07fa23bc16313a2116e01181288837051420d41f983f220320ffc293059a03040ff832a88ab0304430444b811a0ba2156c95b055a256221fc311092d104e1a68378873f034448688ed0f610396483839e812b0254072409d812a0272031c09500c5039e04a80e6818b0254062407b812a01ea1fdc09514c5022e04a808a8493)))) (q (q (q (ReplayFast.packedGroup 6 0x5340a4439b8646111214cc2cb144d07de14c81f68037051c00d89c0850724a4141892685e70bcc34f437b89820e2c2b7437595ae28321acc85f08c90d5e13f892c858f217c4e14261858e098219bc5711386102a193ca4b0d410c5617d81590076038a17ac3a912410b1e53482c685e719cc1498688858f205441142bb80b2287a152c995077226ba151c24515f6206a130c813103d09562718674845f0b441de823305e501b6091806d11b104de01b8164818f156452a8077047e1d5a036c06d16d62af2051cb6b156d01b646a84ef00da2af406380a3161e2bbc0aa84a50022138c1308a9515861ee41658293097204dc3d5831f048213da09bc42f080a11a400c896314a20a92063c8d509de01b455e824d018e028c2528011045e04dc2718a950fca1ba45618ae10f7205f448282cb0526146c28b83b306760abc31d8b5c826f01b455e80a3049a031c5c7891b1396138c56187b90fca0a4c09b422f89c61f941db40a389de028a0f3c4330b99028e46b806d157a00440f3825505462c3c08e822f086e0a9c27180a3151a2bd43fa813b152a1ee456185bf09fa04bc149831f13310a8e46b801100da2af40f3825509c6129458880c70c4e2a543748a91160e2b0c0be89050596145c28e833b08462d7431d82ea84ab095446b82b904c3138c54a87ef0f722b0c2ea824705262b9212fc31f052d095627186e90fde2e7c2df40c7867a15341ac80c7097508be19e8359045e03ec25d422f867a0d6425d8309015a1ec20f3cabd00da2e3c46b885b15de10cc13a834509362ea438681bb9216064611180d6826f07d44ad406d89de01b204dc0870416233c0c8808a80db235427184b909c611bc55e806d026e06ec20b824d094a004425f809b0fae16342ba854709c610bc2528a950592277415d823f00ee1ed427e81e704aa025c117853d14320a44232843b082a10641c086b284ab16342a38ad904e21eca0f3c42f038a1ec41bd8a970eed026e08e8a8d0fae04742c68547089e026c15d823f00ee116c41f41bb885e101405184690bd605d209bc1df00da2af41268011094a07d443a8137082e12fc2c685910a32151c1da81e703761eea0f3ca9513ba08fc3da81e7120a0d5c369413789c604dc0e4c1c91529079e2f083750c0106ee22686d8826f10144d6406d80da046e27184b880db0a3c0dd811b094a00441bf84eb00da1f1c3e983d305920c542c6858b152e04dc130406d849a2af408d81bb00da138c2528011152a09541bf8563073623f446584db047e13f40f387af062a097a036c4eb094a0044107806d0f8e1f4c1e98315054501b627184a500222a5403682558b1a12fc0e4c3150fad01b615c806d041e0dfc00885630b0623f40bd810b039206c20f3c431138a285c14441c980ee154c2a38011057201b45b5837706a211e451383c280db1f3403641bb82362af42528011068a023417a81bb058e08fc0e481e70302119c03941e783ba0cdc0f341c9851e023425283450376138c11f801111ea15841d889e10b2212fc4e7808d09be09541a282f5058e216c1a88ac30392161c19341c99586225c3dc411b83be11bc126811b0dbe17fc3e0854300f2147421181c8823711bc008857906fe05f448c81110caa046c32b45438dbe17fc48287c089c3082c0c8446f90ea2af2233c37f0b8d116e2498728889f1e8c13887c281472454051444d920a17ea0c8c19113ae1c5c486441f886e1a421e9c4bf062a176a1e7c43507a622321e1c2bb0f5d0ef61688a8114c90ede2718579051e2c1435b43a7822217ba1c7c19908de12fa1bac12f077a181a1b0c25306390d5e13886e08573130c19e80a884bf097c08786b1052e1aba12fc655052e194a0fcc4e30f71072e24e81ca81ff165c12f82b90cf5020624a8080810b07e4042400581fe0012030c40500c10d0e2db841e846f082c11b4339846a215a0eac38703a90cd647882fa865f12c41e1432d898a0d0a18cc1ef0e590c1622184e085df12741d342ed806e0d5a076c1670dc5001600280ec85bb10b430a42b594fe0cd2151c58d0b1609861bf82c916fe2c2212dc4330e19092616b82a300ae1e441b0421782b600a6014826c83c72a3446b40eb892e056c1778b62811f03ac047825b0af9063e026818e83b3076440383151009076618c831f1081069e08581a710560e8a040c1870102098418e406d80da1eea0e4c7d105761f020aac08d1201004600888d4808b0554022413784121dca08dc3150592078a049c0bd00ca02ea008c0110391018612c88b880230dd40088093026e083c030811502361c2c0ec82d5065a092c5c441d980221c2c09b83750126083c030843316e2046c08a82d5034e29ac15a40618936004c1eb8061011a06c209bcba7002600440ec8223012610cc1ba8b71042e189c0fa890f026d0766008837504161314049843316e204de38682b48193156415d885c812709340e4809306ea27dc2c040938022004c04983d703920164219844d079e119c2a181370f7e1e62049c01108660f5c04985348147092410780c8812700442c0870b07ae004c0498433153a1ed4546862703ea08fc0858abd109e11842948377061a03cc0ec820509c60bb44c48787062a1e2a049c09300222e9c1ba870b01460924064c11d0a6601f40d840a386ea00440098ba701260cbc24e870b07ae) (ReplayFast.packedGroup 6 0x7cc29b40eb8436087202ecb1100b901ee53a82c70211017602e805f951a235202ec05d00be07cc07d405f80ba017c0838a2d11ad019e13887d680bf01740f9810700f6103402f82e9118e01f4051805d0a6e132c07f818309321b2448d80eb15da0e6c03384e30a7213bc1628952820f0e241c381f305d2231c03e83c1020e147209dc14b085211945288a1a81ff112c02e4099971e2ada02fc201038a10bc206405d80ba017c3d880fb030a0824262849900da0e143b68a7508520b1c03e80ad0112042419183c10296056c11a83bf096e0c2407084d880bf017401f80ff002201b4208876d047e095c27184ef09d616fc09188d7152a13f425c8467094a2a3418f84bf0fea16342c8858b025e151c1da8521037a06fc17389dd00be11c404c411b863e295204cc2db025e2c0c04c83650a01017633b806c807f00fc02e84ef09c601b414785bf0246235c55b87b90d6e046c21381550f96091c48885610ace0eb421082af052205642af843b0fb21fd202ec4ef09c600fc111806d0b7e048c46b823114ea2a3452382c70fea1eac097894b00ba086c4a8411b849e0fcc1fc8571113100461eb8a750021017604683ab168500fe08d813b007e017413b84e903120c943f6403f823604ec01f88d70a662a340c3c4e90786159420a413b823600fc24a88370276226c10b818710b2091c0c4c2230e3a251c48d8990830f02343ff8a6b157104ee08d803f030e124c352876304461c743ff84f3115210bc54681c50276228448d812f1295046e08d805d03fe06220d0c427088e0eba0c4c4e30342093c25c828f152a13bc0e481fa80bb00fc24a808d00b9046e01f82e10312061c036876d14ea0c3c1eb811b047e138c0d081d9097e16342a384fd152a13bc4ef87d685c31494036403f807e01f41f4403f807e0fa45ce82e104461c740f18277128d0b860ff803e85af12e44924277842e13a433283e30d69085e44d8b0d0d8d07fe036857111ad07ee14b87b880bb29ac55b403f893a12dc0fd84c307d209dc02e821703fe088c1e9806d007e1c742518a95054e091c4c884e9021e1b1a0ffc1fb03fe235a153c4e90d4907fe24e8ab70a52036202ec4b703f60fa413b849d04460174036871d03fe2bd4044845480bb12dc0fd83e9093a017404482ee84ef130c24e80910106038c16b41ff82f2114419989a083f707ec1f484b7093a07fc46b808904ee130407182e083ff02341f441fb87d212dc24e808d084a01b41938559083610bc57a8573054e04ec0ff81fb02a210142e54425898212121f4c425156d09de03683d3152a185c20d827707d1109629481b085c3125c17084250889121621483850a850bbe1a581090139018e03182ee820f041c1a5804d027111561a5809c889b1df4149878e8017002c00782e0807f1ae441888330ce600fc3be443d905e21bc149889287c7043c3f643c180fa022400b439f8e2e03421cbc1850412275c226839e85fb1edc3fb82930fb50116011804485f30b2c17c402980521bdc0d842f9848e171a0b9c43302e509de13b87590e4a17c43a0874d07be03041cb85d484ef0dfc256827705fa060417c84fb0fe6149c2ad42fd8f2e1e243c783df0d860bf427c42f983020e0454b84fb0a46155417c87db08aa181213bc77d0c1a20c43db827710510c9e03684ad0c2e0c9c1f484af07020f8c3a487250be21d843a083c10e990f8e1c08487030210f427d83e3090912be2ab889e887b04bc1c0856d09f610f4242c52709090c9e0368326895b12b43a484ab0eb112b625684af10c9149633b83610ed90f6e03e83da89471fb433284a30f910f6e08c83da80bb10a409d82c700b90fa6036875d0fee0fa430e44a389461ad220dc41b0c45128e39c87f30faa1dd40c084ad06fa1c1c2d943db86960f6a20dc6890d3e178c34386470c9a128c33943e98af61e6a0ffc6130c1a18442fa861b0be2187458582930956106a0fdc5730ade15d41f481810af607ec29281fe87d31cf43a087490e9a1d74120831307d115ee43b8277113915d63cb87250f1e1df43cd812f0526011c4a745738c461aa436286ad0bce09dc35f456f90861d14429868104ee1dfa18ac8ed0629106e1c0841a8acb09c43ea455d969620922a1c5430389121e3ba84f30f3d121630f879f167e1d84571887a863b10d4249831d04c60712192cb19152906ce167859b0366135c1924067890e1224242812d09aa135c0e280670d920c8a0ffc1ff0f2d156e3cb861b10e6261c3ac41ff8c362194439883103fe1b1216bc249084a0b5a2acc6b50c0a1ce43db87d50eea1f6c25187f68aaf13cc3f943c1887a155a185c37d08b5019600b83c100ca0c2a2a6c2dd004223a22a1c15b149914f627184ef139d14e627184ef1586236414987b886570b34195451d831e200a28bc37305f513de49084fc853f005c14f83c689bf091c2e4432b81820caa26dcb8f152912ee3fe83fc88f31c3455b446993ae113448644678eee060439d445b848e2ab446540e181c2275a227c0fd0452113607e80f113ad0d8613283608833016456344178722111220ac7f309d222821e1c4e316250ef61de83c310a10fb6147853887a701b429c421b8e3a0c7c3c5872b0432086c38c414d811a05321e1c241048a20ba1dec243048a209a1dcc5ad028a16e21dbc4e50e6d0ece26183ec829b)) (q (ReplayFast.packedGroup 6 0x2e05d8001001a002c1ca8127037a009401d803713aa03ec01f84d5138d06f62e880bb872a02ec56d858f11022adc0b6814b065e23aa05dc0a30175032624f8ae88177004c2378adb13aa00fc08584e309de2a543dc87d7048e2bec41d40638986018a030c06103da07c431c403993de23bc232400b957a0e540058adb02961b6c2c7818f065d00ce052890308fe29cc0998095006602ea005cadb041e03ec08581dd0ed6023403b8abd0026235415c800b007214b4064403991aa002c55e8adb0572083c07d810b03ba1dac046807700260b7c06480278982009c2af400b957a2b6c46a82b903ba1dac04681bd007200ec025804f00161b5a0decabd15b6235410780fb03ba1dac00980e30572042c0468077019312f40de84e3019106f62a583b1024723f446c40e3857210cc10780fb022a1dac03e808913aa048c07185950aee06f40e880a10a2d06f65aa8376832f27e40eb417d878a242c0be40c981921f2c0f88682831307c4319417d89660d040e983d5014229220b7c05500ae115a0adc17107a902162b8808482b309340684147890622120a0c4e30c1d04f600a8ab2824708240ad40d18146034208dc7f50cce16cc35b403d84162da44748109006e00f418882b508320bb2033c4fd09c613bc03387f481a30e540688ab681bb091408d40d181a203741f583f107e604f206ec8d700da13040ac803f0216109c06e820f05721c3427784e30b7e048c5618a9509722bf4123831f07461eac2b481a108b205043fa40dd807e03741a988750246129427184b90b7e13bc0368a950dee091c14b8961063e1eac0d0814714ee05ba0a0c12f028105be097894c82b708940c2846882b313bc31384e3007e042c544812500da048c46b817d0a2a1da43fa4003800600bc06c400380060b742498007011500fe008803f051d007e00f816481e30d54267403f81e200fc0fc81f104a900fe55e84e301e200fc0ac844b1015056627784e301e2077401f8013101614dc0a58a950fae199c107824710762d9c35b414b8b1e22240b688808263091c17540f18262034627781f8800723a416e820716f22da4176800301e203445cc883d06b60a7415b4131826200fc27784e30b7e07cc07d88c7041e012435b810f128904c606f803f0026138c55a84ef152a2c1c1238667022222ea06fc875156d00fe2df803f03d2048a01fc4ef03f213bc06f85bf07e6138c01f8197022205f409881f5131e1da428d83b10746090c27e814791ae100c3fa403f8b7e0fcc27180df094a01b426086e90b8a235c55b8427028e1eac0d087f506fa052c01f8467041e0ae438687dd05f21f2a0a5c49d030a08243d8878301c303841bb414780da109c1f984c104f2090c0a3820f0e1a097c3e541478b8a004401f86b70f6212040878b9d04ce252209ec4ef00da0da43f581a10ca104ee1ef87d8826307841d34109872207da066c2d304050146142852a8037006c02840a7894e0c12045c839107a0a8202fc2470745004602f80108107029c13d4011849a0042030c65f03de1b8200dc62d0da9004600d8010804b00940f881ed0b3d00962d781ef0b41007e010860a8023235c008802500c2007c5a7853c80232adc271813b004a022c0088083019a0fdc25f858d0aa6042429c84ef15862a443eb832b0eed042612982490e85020e01284e3019a020c29f40cd885e0714248879c8107022c008813b07ee12fc2c684dd047e020c29c82ae8107022c012825304ca13141a28499003e01842db80cd0696005c3b38082819b0334117408383160b4404181090262073c09e80ba827700945a7801e825b0b3c06240ff870a10a417b85311385022e0128ba70eda0e14214808b05ee2eb44e14025804a006e00d8ada804b03fc012810789c613bc0e440ff91ae009400f80a501fe168a012c01b0022009207fca41145903ae58386e8804b15e454a80251521031e27786e503de05ba05ec49109161d2a03dc3fd0e861e14119824880bb0294520401f9622007a012c07908da2a8c25f401f803e2ea40f1806d14ea1db412b84c109320f9c206401f803e01b42148a750eda006c02e8ba900f6009412e860a804b077c0fa8025044603ac2a8892a80f72ea4036842900f5022e2148b9a80bb006c036805d03ea077c4ae8a85123d01ee2608478804b0b7401288e880bb29d43b6828503ea077c496401f80be2adc5b5806d14ea2354202801f00ba03fc287831a80bb017403688d50cee0e14214876d04a6031a02ec743067e01b43b6826504a60e1446a8677003612643c1821501160c4403d401f803601b453a88d5080a1db402e8af51726276c07f81f50eda19dc14f801f017903fe46a806d0eda04ec2248a1b0a15017600d806d0eda10a41c2867709821264129826500ba2adc168870d15de085425b843e80bb006c036805d11a9031e17b82a100ae145a02ec76d14ea077c0fa813b08be267200dc05d122a235407f84930a6620fc1b085a30036094418e401b81fe060c02e8915092620fc1b088d50a6601b444a820f018e068c576801b0296117c27182d6818f2adc02e820f028e077446a82b909c6235454680ff03062a0c00884bf0b1a151c02e8915092620fc1b08437041e041c0638ac2820f13bc3e540ff80ba083c09680ff03e601b207fcab711aa1db41c2805d041e10dc15c833481f7) (ReplayFast.packedGroup 6 0x1ffa039c0d100e5033e201828c818f10541dd82a4817b0b0c59e40b984262b02059c1a514dd00d62838034801702cc21b8499138e055c00540b3891610dc05981d5112a0aac12b87670986122c24184c1117e02dc15482c1050211841e58261118102de06b828b13fa284c00488b68167122c54c84cb162210dc05981651166154445840b3962202cc5b58a19091622d45428b0109e102ce1d484c9086e0af2057c1850306088c050c71d04fe24ba04ec185089d00660c28018812f09fc4944095918e2702049c27506e102460088b148113101427f4083904a1ea410c877880fb248458a4075823e045c00b40718012077a033c0af051901962178461083a0b045188a1b093214a41d94061880a10bc30c85510389015640b882508862072020c48f099606c201cc1990af100de1038493107100ce0728a32806308944ec8128804b113c0b68a7c803729ec1ac4019889e05a453e400b886a26e2004c019001219fc005818f004a19dc48a85bb144617042ef85b9003608644cd40258b4e16f40f885d280330064004401b8772176200cc0250065002600c801b0062002424684c50b1e220409a8b550b11002600d801903061274018839903ba163c4408133078200240d740318036006436d814b156d009e01384b5030612741678a07012204140414027830612740d7814902320484265808301cd006e00c81dd0062235c00d80270f6a0ffc01b8a3916fa10ac1374037806212cc00d83830032060c24e88d7151a1ed40158119013a0774314836d06722b2c0388009801202ca018c019003600dc01c812100620f6c46b403180ce00c201cc1c9003100de0e780188063061c01b4027841e047429b401b80160fb200cc0190062002c01c81dd003610dc25984011226290c1c180510126084200dc8d7018e0064018800b007210dc0ee840516a21184297809706ed0066588801b004e00c40058039086e077400c804107fe01d2020c0a507062d3c05c82aa803302941c184b309321fc454c8019022e02dc5738065065a0fbc5aa83628037002c0638039004e0e0c02a8031086e126405e8075151a1ed41ff880b022e047c02080890036276c13480a10e6a167456c8acf0abe1514067844113c227b404a40278062002c01c843703ba0184052805d169e009a030c06100aa09c405e407580ea13944054039807201f2063c4e70c6902f631886fc81732e4c05b40a18c5e2cba04ac0950e0101860308b450fe501d6063807481071264248848b070e12d40c68083002d01c6038849680632b6c01840958cb207b40c44089868a02e416a8253035900c6588803080332a340528499079e098c00c89eb02660252018c0a1011200c446b40a1811212640ee80a1096a02945a780bd11ae10bc01340a1956e022446b80ed00aa028437e40ed885e12641bb852902a20ecc071c8df14a20daa050c2710829001621780ed14ba001409c409786062cac1804089801601f634a870903d61fb2031c42f0e450156315866f0dde07ac3d44039879207c40f786de806312cc3da83ff151a09cc0158b8c804f0bfc2b580b680330944131818c8017006400585b4803300641ca8ab7004e052c19786da804f00644ea8ab70306127400581dd006200e43b5820f05be01dc03e8089011a14dc00a838d0216018c30b88d7004e0154037ca9511b2062c56f4055868e23840ba8a19069e05f45154039806212cc55b801903060e540ee81cd06a623b42948a8f07c20d040e98103014200e411386c106f100e6259815a806300644ea8ab70306002c0ee81cd021600c43b5820f022a01dc046805511ae10cc15c861700de049c01c809707ae17ac230816f08d2089c14680ab03a1025e0e3817915bd01be2198115041e27540c1849d068e0acc04b8175028e00e450c81d300de05c4515405581c6235a018c1cd00322adc24e800b03ae06a404481d9024a015402c8379067a00c20bac8e106e210c42618294824b049422b82c306ed04961ca812506f2134c0ba846483b30e5447683530982235c21380d911c20f1c5b2831483af00640e7c1dd156e060c2948148824f049c54a406f83062d6403741cd803207260ee8ba90a6d071e42a889d061620ca092c3d9024905e654a8317037904962048179024904fe1538664824b114409240b3839a02ca092c333135100660058019006716ac2d881eb0b8100662bc8ab7161e04fc1eb8ab7024a0064405800b03ba235c274843316d614a45d1866508c2006c1d983df08762bc420a81a100661104268837f01e104fe005880b156e13a4332811103910496005880b03b2002c40584e90786199408881cf0016202c274866502220f0c00c88d708662adc0e3839509360d142bf877516d6006c5a784bb0486134457883a306aa030416682d88033002c4058ab7072a049459081d703c20f5c5b58019027e13a4332413f827e250c4a088df14a2294a0f0cb21101613a40e4c875152a1b9c5b5801b048e07220ebc00b1016075c0ecc4e907860fd433241d780162c8440584e90786037c0e7ca950dce09140e4c4750745065e03c868080f71e3403d406f8306065c03741bf8536092c11e418b955604c20bfc2930a7605fc2bc4127882a06f40c58127078506f623e87d48317209443688a1024f0f7415140fb83162de205dc837048e216201bc55d1141))) (q (q (ReplayFast.packedGroup 6 0x279428f8b4f0496007c2168031067e00cc00b8309170e290417b4017813e2a9400b8323006e0882019c42d07260132018c04b003f0b3c4f2851f003e2cec5d4860b0866235a00fc03104960b3c59d8ba9056a007c385824b059e2cec24d803313a2133400b403393ca00cc04f807f16be034c18440338962147c4f2807b13962d3c018870b0496096411f82cf1676005c08a806d082a1c7403881f50af226ac179843d05fa00cc0414031806203d44f2851f169e23240ae403181ea092c12c82cf1676279400f8b4f093600c4258890315ba274404f8343002e274c1108367009e2402018c0f5169e011c01889010e860142018c259059e2cec4f28b4f0062088c027c08d09c204a2018c2f1006209644f2849b00f6242c20440478062092c12c8b4f059e0c241838489008e0234111809b0b0a1022023c09f04960b3c59d89e5169e2ea43a18223119e011c00b403181ea09641678b3b13ca147c5a78ba900a601542cd874309a6013c1848aa5006208ac284404f8e86240407a82cf167627945a78ba906ce013c15d81b3025229e4023405580a62d3c04689f9051a02ac18480bd00e201b4063405391e603d45a789010e860144033830880a310641b3401f8a3e2d3c5d482cf098e120c245848f0992076c50489e5003e130426189cb01ae13141ba80f50455013617d8b6505ed012e5d4849b1581011e080839f13b10116207840b088e0cda01ac0df020d00b6004807280570b4c0df402780d202ca011c4a10055007600484b88037002451f401982e205ca008c42d0669003e042802c801b0e145c1400b868e228a000c50f0001001646c8adf05262b0a000c377001e002c00e83ff02de10bc232800f00160ffc00e816f000a1014385800116d60d4405b841506f200340de400b800a003c1ff84050e1600041a88b6b003a10bc5da8011016e10540de800b001b0d1430b82710031002e0028bb5001a0dac02c800f07fe10bc008870b016e10545b5801d15ee1264485800b044e035c20f4019882a207440085051011003e385842f060200345b5801d15ee10bc24c805701e603e407b80d700a609bc29a8a8d0f6a2a745d78045040a006438684b3001e0144067401980e201b40fa871d12ad003e30c8b930169003600e8005085e038c00783ff001900465da8464801f0014071826e801b11940b78bb4800b2dac00e870b000a00341ae842f0a6a0f5c007816b016e105400d837909ae009c000801d16d61c2c002800d001e05ac1af835d085e14d45888047016e004446080190046071413e8493148202b40d84023801e0074385800510ea2dac000835f06ba10bc00685351622011c0b580b70022009c26b840513b6008c0b480db1089008e00e816b06ba10bc29a840506be029c4918023165a02841e1401995ee0ea41d280e51192006438e8adf11ca26ca013c00106be0d743858005003a10bc5b5800d0a6a2c44023800f02d602dc00880710af20de426b801d082a05ac01380a702d2232417f80da804f04fc4918b2d11b213a458b8381021a1dd2008c0610856009a007cb6b085e00743858005001a0d7429a8b11008e10141af8465167a003c30c876700220714013c05d0e5e124c1bc86c10e3a24ea007c42f16d60074385800d06ba14d4202800f012e0242007c35d003a1c2c006842f0a6a0ea44908088801b0ffc1af842f060100161ae835f061a2ea45888b6b085e1422000c0050096013c1b58005087610bc232843b085e066c21d8063162200044e0804d001e00341a8801d085e126409c8035004e01b45118ba909b2182448a870d0205009e2eb85df08861762002c43b16d6007421780d9016e03a423083d707fe105402a80ff015e001407e801b80fa03b2002c3ff085e006c0b38027000903f606c843b016e0154217846107fe03f420a40af8876036405b80ff00aa10bc23083ff082a01c405780fd877625e2057c3ff16d610bc00d8167169e001202ac43b01b202dc217846107fe018c00e810500aa02840de841504e20152050c42f08c2018c1bc84d70142186405888fb00c102861af81f311920de426b80a1015a03f405781b081430de426b81f3016a068c07080a0820b10ec217846103ea21d407f8b11020503fe21d80d9016e10bc23083ff082a018c00e80ff00a9040e21782ff014a01742b58061016903f630c82f481d32dac00e8af7085e131406b80f9108902de0318b6b003a2bdc00880e90c3202da074cb6b002210bc24c80e902a6136430483a916d6004430c84f681d32dac0088619003a294403688df140a0e941d480e5003a01b45b5801116220dac5c780e9014a02d2072c32106d5036621d87ac814f135c07e820503262e62041c44d0f3501f609f800901ca079409787f705fa029a032c2ad15bd002e0158351003a12641b58a51057e242c0058599070206f4032883710fa1e84166817e80cb0e042218ac301e22b7a015c4a7095621b2011c357010624aa00ecb6b01b2008c015806500fa00740a8828309f901f606c80230056019400e815100f903660328151138201940a880d909fd03fe13881bc81b30de4032842f08ca0d1419e806502a224845d6841704d101965d880651589008e2948385085e071424c80d901fd008601080230f61031e063897881db002459140e780ae01640278453060205da072c76303ca) (ReplayFast.packedGroup 6 0x13412381b50ad211641ef802d028500560aa88d715de2b0c0068579003a2dac43a8a950596005200ec07712022a5403c8019961e2b8200aca950112091c23a806f074206841be8030801b235c006808d0027043c026400d956e2bbc56180150026158408584331752003409b8a950596013408885790032100c018837d003a00e4253833b02f606c403b845b002d007655b843302162ea409b8019080600c402681110af2004c2b083ad09d20074232843b0276052c015401d88662ea409b837706be0d74186401988660ddc1af8300802b2adc1ca801480270e5446b8013156e00561bb835f06ba0f34046810f009e13a400a401381be2a5446b8013156e005e5b5808880272ac42ea800b806215c446c4009956e0024005843300ae082c0288019000201940af801308d21b0453c8b6d0139004e10584c5092a12240c280168017002400581628013002407c8376801310cc105806500ae006411486eb00b6004c219820b00ca2b0c02b800b00020fb4262825b012a00740048578803b0f5c07383768027082c10f8b6c8013236403f800902220074009804905310256219820b00ca015c005800106de29e4001407f91b22b8454a862501110026004807e809f0024027400580120012024c009009102460048b24811f002405d408d80122c5a037c00900dd022e00481bc8113002456f40878012229a042c0090779020e004871c81030024373406d80122c2a033c0090ee9017e00487b6807f002435a403980121ffa01ac009111500ae0048762803f0024389401d801219ca00ac0090cc9004e3408009956e00d41478009014600e400a849105a60b4404581590026007c2c685630146007401f810b0245007602f80150072002400e8433014600ac452405f82b2007c2c68563002600e44c988f4803b002400a848d0a8200e200ac00900be005401c8013003e16342b1801d00ce028c01f810b074608fc3ce8abc80cf0d3404781a71155005601c80a3002a00fc043806700da00e40518015007e007c2c68563002606ac11f88f50e1e0444277866080cf00e40518015007e0d340338008802b007c2c68563002600e40518009072a042c09e86fb074608fc0368015018901b6009801f0b1a158c1d1823f00721e7447e87e0802b1e1400a4039801200e402fc06d157a00bc0684039952a004c00f858d0ac600e4085805f09de028c0fc40398146093401f4009849a00240a080811569002604080d1003e163428c8563002600241ce847300710206068801f0b1a158c009808109de138c35b87f911fe199a040c01d01a2007c2c6856309de23540d084e3023501fe17285ec80fb090427f407b8692014446b4075862613fa039c00b156d01c6089819e80d316a43ea401d806e0072017c02f0d95005e017801680cf00bc05c4065805e0eca031c02f11c10186017878280bb00bc22e4059805e279a02bc02f04190146017890a803b138c00e804b11a50076277828f01a200745a6805109fe0a3c54a831f00ae0fc4051829703f1015e24f84a50e75007627f828f07e22b0c02b8a95063e0374211859309c6007439d84a5097d015e1478abd0826034202ac04b11ad002e017800a80a700bc10484c500020ecc0e5839680a3138c00e404f8d4a043c44d40358002235200fc4e309de13b43f380130012007c27780c9006a12fa00fc8d5000213bc27187ef003e2d3c3e5831f014a13f4587804f0fea0df402886db0295007e5a784ef0026002427184bf09421fd446a80010fde007c25a8001093a00dc0c18403163a2dac48b8a9b0a25014655b88d7161e13bc00087ef0af203ac18c8666809f00044818b6b163a08d437b803e803f15e4575801e806f00dc58a84fd006f00dc00481f306ad01362df813e805b01c401681e903ca077455b804f0f9201341048185044a03841bc404f83ba14a40a6404d805a07940f48ab7009a013c3ba80090e3a2c3c30281fd0a1e2b0a027c35115aa08b2026c02d03d22adc58781e50eea01c4004871d0c0a055457787c9158607f41a88376808b01144d8404b80022ada016c0ed009600b4004800107a100b6076824d0059012e07681f100120edc00e4049832e18f2023c2470e9e1bb201dc14f14d900de30c80948043008402440338382070a018c41509de118c20a402b89220b44169808a804b0614012401f8026002425f838f08d62422008cba913ca2e3c48088f900221fc4129801f00fe19dc21b80750c15007e1a2801117522d3c3f88b8f15de272c019884680232e3c5d48345093600ac5778011143a1e0c06a8030802300ac5778439171e003401b82b100220a541bb4011806e00ec01580cd15de23e44808b8f169e2ea4167849b09820044258838b06f6007c594832d01020652008cb8f006e003401d8aef12022ea420384ff12620fec30c8010806f2d3c0158ba907ca00ce2628190805700ac006809905e21f3c55b88d700632d3c5d4849b0376096a015c901156d007e4e883930021005e23b815e801b0b3c59d851f13ca010c00b86bd0f0a003400f8b89169e0a24058806d00e2019200fcaf7051202ac184400d859e005c5c487850d7a2cec4f2851f169e2ea400a88d7001a079c1fd812d0056007c186807103ea04a407a803f0a9a1c744c4401f802e147c5d48a0909a627942844015802a00ca00bc2cf1676)) (q (ReplayFast.packedGroup 5 0x41f6843306fe0014348800f00d603c403a843b088628dc018400580260d54002401581460134588801500960fb454a801b00be00fc123810f0006022c55b84a90592008c0108209030a009c46c806f06fe29b403b85610f62089419d835313ae00945018029115a2e944a681b91271009e026804b07da2a5400d805f007e000c0458ab70046109c02940238592043c1238067004e2364011801d06f1009e0a2803a8047157c0d082910a1a008a00dc4e9002b01344fa8abf007213d401a800107da013c047895f0b9e1444238837d06fe000c045854905ce00c446c81a100e900360098060801301e401b400791ae001c55b801300a1001e46b800914fa003405f805507da001c46c88d70082006c00a8073000601b454a80890262278c430401b91ae082c2628032802b0204274802c801b235c0048684800f235c004868b00aa010410584c5001a03ec11b850316f2081422484950912064c0138007002a03bc00d803d02120164510403d827a030a00ac5030d160dca003c449041613140b0803d11d201740038014804f235c00480fb16f2010410584c5004e00f42a64027804e00ce12d8ab6800f010c00380c2805b007c55f4025841200cc0124003800600b455b402b80aa000c1f64023952a024403e82e6803b2ccc018801d008a015c024804d048e0b2c1be84d707be06d422d856115c2000c045807713c20304011832909be0d540bd8181029207cc0154057956e0d1c0444049956e0d1454a404580262ada020c07b156d00de16482ea805b00041f6401f803e01e4310401b81962b0a00ac3311585004e19e8ac2801f130c561400d801229f2002c2cb06fe13e437a83d708761822001c8d7001e236400980a301120014006800306fe08ea009caef156d003e0068ab715de003a006cab7001a13fc11f824509b5003e0078a95156e2dac55b8345171e00341ca8093082e09aa007cac3084e000c55b800d09fe003c2bc801300f22b8400d8057002a15a423d8a29003b1f8c033401590e215c4018401388ea2d5c008c3a10a9e11cc0ce400f85c6109c55b800d072a00dc026800f0ae200c42058ba116d6099c4cb812f0059000e55b800d09fe0e5408580150982235c009808d175200440178063010a099c001801d0af200dc00780830446011200ac8d70216004c04680150af20076088804c802b10cc55b8ba900ca2b0c0088a950596003427f824511b201341fa8aff00ee01040318089000a04aa006cab711ae0e545778ac3002a2a541658b6b01120034018857108060a1c46c8377153609b41bf8351036e22ba006c015152a00345b5801d011100b65668ba4803b) (q (ReplayFast.packedGroup 3 0x28cc0264003801a001454a80391516003c033800301162adc16484a900020fb4004854517020df41bf800a80132adc001808b00120062007ca95000e00ac03482c9007e0014545800d156e00041f68b110226020423a801105d5003654a8ab700020fb41238016800b00540038ab7152a028c044800509d21f8c00688d90036003c00980a88037028c0448b3905262adc00083ed06922b840608046801b2adc00083ed0006083c0038061001a00bc00e8ae10342157c06080870471001600a8a950146022455b800107da000c045820f000e00e4033800511b20184006802f003a2b840d0855f0182024411c40058952) (ReplayFast.packedGroup 1 0xdf11ae000c00680050af22adc54a84e900120004405854f07da11ec00587e3000e2c44046801f00e1002e55b800107da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17542 : (runProg 6 (evenMask 217) (s17542,get4 s17542 0) p17542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  intro h8 h35 h40 h64 h76 h80 h84 h85 h96 h99 h104 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s17542 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5661 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1495 u85 85),Z2695,(R Z4986 u96 96)⟩,⟨⟨Z476,Z5840,Z476,Z476⟩,(R u40 (R u35 Z1824 35) 40),(R u121 Z2953 121),(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6428,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u35 Z2198 35),Z3428,(R Z5395 u124 124)⟩,⟨⟨(R u57 Z1248 57),(R (R (R (R Z7440 u16 16) u24 24) u80 80) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2518 57),Z3833,(R Z5550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5705 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1600 u96 96),(R Z2767 u85 85),(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u76 Z525 76),(R (R Z5868 u124 124) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,Z1919,(R u57 Z3020 57),(R (R Z5190 u84 84) u124 124)⟩,⟨⟨Z910,(R (R (R Z6785 u4 4) u16 16) u80 80),Z910,Z910⟩,Z2259,Z3572,Z5426⟩,⟨⟨Z1316,(R Z7704 u24 24),Z1316,Z1316⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4140 u84 84) u96 96),(R (R Z5586 u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5760 u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1723,Z2830,(R Z5088 u84 84)⟩,⟨⟨Z609,(R Z6028 u4 4),Z609,Z609⟩,(R u71 Z2019 71),(R u126 (R u121 Z3155 121) 126),(R Z5296 u124 124)⟩,⟨⟨(R Z992 u24 24),(R Z6946 u6 6),(R Z992 u24 24),(R Z992 u24 24)⟩,(R u126 Z2382 126),Z3689,(R Z5462 u124 124)⟩,⟨Z1369,Z2643,(R (R Z4464 u96 96) u124 124),(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5799,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1756,(R (R Z2925 u104 104) u128 128),(R (R Z5123 u84 84) u96 96)⟩,⟨⟨Z685,(R (R Z6294 u16 16) u80 80),Z685,Z685⟩,Z2131,Z3231,(R Z5347 u96 96)⟩,⟨⟨(R Z1125 u85 85),(R Z7014 u6 6),(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R Z2448 u127 127),Z3775,(R Z5506 u124 124)⟩,⟨Z1396,Z2671,(R (R Z4908 u84 84) u96 96),(R Z5634 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5685 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u126 Z1533 126),(R (R Z2714 u84 84) u124 124),Z4995⟩,⟨⟨(R u76 Z480 76),(R Z5851 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R (R Z1866 u99 99) u104 104) u108 108),(R u121 Z2957 121),(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R Z859 u85 85),(R Z6472 u85 85),(R Z859 u85 85),(R Z859 u85 85)⟩,(R (R Z2237 u99 99) u108 108),Z3458,(R Z5406 u124 124)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7444 u16 16) u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2542 121),Z3854,(R Z5557 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5730 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1604 u96 96) u127 127),(R u126 Z2803 126),(R (R Z5075 u84 84) u96 96)⟩,⟨⟨Z545,(R (R Z5872 u124 124) u127 127),Z545,Z545⟩,Z1923,(R u57 Z3030 57),(R Z5220 u124 124)⟩,⟨⟨(R Z914 u84 84),(R (R (R Z6835 u4 4) u24 24) u108 108),(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R Z2318 u46 46) u61 61),Z3595,(R Z5432 u96 96)⟩,⟨⟨Z1331,(R Z7732 u24 24),Z1331,Z1331⟩,Z2602,(R (R Z4182 u84 84) u124 124),(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨Z298,Z5771,Z298,Z298⟩,Z1739,Z2854,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z637,(R (R Z6112 u16 16) u80 80),Z637,Z637⟩,(R u57 Z2086 57),(R u126 Z3198 126),(R Z5314 u96 96)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z6951 u6 6),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R u126 Z2390 126),Z3710,(R Z5479 u124 124)⟩,⟨Z1378,Z2652,Z4568,(R (R Z5615 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5814 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1760,(R (R Z2930 u104 104) u128 128),(R Z5132 u84 84)⟩,⟨⟨(R Z702 u80 80),(R (R Z6310 u16 16) u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R Z2159 u46 46) u58 58),(R u64 (R u62 Z3268 62) 64),(R (R Z5351 u96 96) u127 127)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z7191 u16 16) u24 24) u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2452 u127 127),Z3783,(R Z5513 u96 96)⟩,⟨Z1403,Z2676,(R Z4936 u127 127),(R Z5638 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5696 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1545 126),Z2719,(R Z5027 u124 124)⟩,⟨⟨Z486,(R Z5856 u127 127),Z486,Z486⟩,Z1871,(R u121 Z2961 121),(R Z5178 u84 84)⟩,⟨⟨Z879,Z6580,Z879,Z879⟩,Z2243,Z3530,(R Z5415 u124 124)⟩,⟨⟨(R u121 Z1279 121),Z7531,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2550 121),Z3862,(R Z5565 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5745 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u35 (R u1 Z1672 1) 35),(R u126 Z2812 126),(R Z5079 u84 84)⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5972 u4 4) u16 16) u80 80),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1957,(R u121 Z3058 121),(R Z5237 u96 96)⟩,⟨⟨Z954,(R (R Z6879 u4 4) u108 108),Z954,Z954⟩,Z2330,Z3645,(R Z5437 u96 96)⟩,⟨⟨Z1339,Z7774,Z1339,Z1339⟩,Z2610,(R Z4308 u124 124),(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5777 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1744,(R Z2872 u127 127),(R (R Z5115 u84 84) u96 96)⟩,⟨⟨Z647,Z6200,Z647,Z647⟩,(R u121 Z2115 121),(R u126 Z3206 126),(R Z5339 u127 127)⟩,⟨⟨(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),(R (R Z6967 u6 6) u108 108),(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54)⟩,Z2401,Z3733,(R Z5493 u127 127)⟩,⟨Z1388,(R Z2663 u99 99),(R Z4672 u127 127),(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5828,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u35 Z1773 35),(R u57 Z2945 57),(R (R Z5137 u84 84) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z6334 u16 16) u80 80) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2180,(R u64 (R u62 Z3278 62) 64),(R Z5371 u124 124)⟩,⟨⟨(R u71 Z1175 71),(R Z7279 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3789,(R Z5517 u96 96)⟩,⟨Z1412,Z2680,(R Z4964 u124 124),(R Z5643 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5701 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1557,(R (R Z2743 u54 54) u61 61),Z5047⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5861 u127 127),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,Z1903,(R u126 (R u121 Z2996 121) 126),(R Z5184 u84 84)⟩,⟨⟨Z899,Z6708,Z899,Z899⟩,Z2250,Z3564,Z5421⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z7619 u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2576,Z3868,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5754,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1703 65),(R u126 Z2818 126),(R Z5083 u84 84)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5996 u4 4),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,(R Z1974 u104 104),(R u64 Z3088 64),(R Z5266 u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z6909 u6 6),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2344,Z3674,(R (R Z5441 u96 96) u124 124)⟩,⟨Z1355,(R u35 Z2623 35),(R Z4416 u124 124),(R (R Z5607 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5788 u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1752,Z2878,(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z652,(R Z6248 u85 85),Z652,Z652⟩,(R u121 Z2123 121),(R (R u126 Z3210 126) u128 128),(R Z5343 u96 96)⟩,⟨⟨Z1119,(R Z6993 u6 6),Z1119,Z1119⟩,Z2428,Z3739,(R Z5501 u124 124)⟩,⟨Z1392,Z2667,(R Z4716 u124 124),(R Z5628 u96 96)⟩⟩,⟨⟨⟨Z459,(R Z5834 u127 127),Z459,Z459⟩,Z1818,(R u121 Z2949 121),(R Z5150 u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R Z6344 u16 16) u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2187,Z3341,(R Z5381 u127 127)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z7413 u16 16) u80 80),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),Z3806,(R Z5530 u124 124)⟩,⟨Z1464,Z2684,(R Z4980 u96 96),(R (R Z5649 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1496,Z2698,(R Z4987 u96 96)⟩,⟨⟨(R u76 Z477 76),(R Z5841 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u40 Z1829 40),(R u121 Z2954 121),(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6440,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u35 Z2207 35),Z3430,(R Z5396 u127 127)⟩,⟨⟨(R u121 Z1265 121),(R (R (R Z7441 u16 16) u24 24) u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2535 121),Z3835,Z5551⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5706 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1601 u96 96) u127 127),(R Z2769 u85 85),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u76 Z526 76),(R Z5869 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,Z1920,(R u57 Z3021 57),(R (R Z5191 u84 84) u127 127)⟩,⟨⟨(R Z911 u84 84),(R (R Z6828 u4 4) u85 85),(R Z911 u84 84),(R Z911 u84 84)⟩,Z2295,Z3574,Z5427⟩,⟨⟨Z1317,(R Z7709 u24 24),Z1317,Z1317⟩,(R (R Z2586 u54 54) u58 58),(R Z4150 u84 84),(R Z5588 u96 96)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5766 u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1724,Z2836,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R (R Z6044 u6 6) u16 16) u80 80),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,(R u71 Z2023 71),(R u126 (R u121 Z3156 121) 126),(R Z5297 u127 127)⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R (R Z6948 u6 6) u24 24),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,(R u126 Z2384 126),Z3691,(R Z5463 u127 127)⟩,⟨Z1372,Z2644,(R (R Z4466 u96 96) u127 127),(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5800 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1757,(R Z2926 u128 128),(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R Z699 u80 80),(R (R Z6296 u16 16) u80 80),(R Z699 u80 80),(R Z699 u80 80)⟩,Z2136,(R u64 (R u62 Z3265 62) 64),(R Z5348 u96 96)⟩,⟨⟨(R Z1126 u85 85),(R Z7025 u6 6),(R Z1126 u85 85),(R Z1126 u85 85)⟩,Z2449,Z3776,(R (R Z5508 u124 124) u127 127)⟩,⟨Z1398,Z2673,(R (R Z4919 u84 84) u124 124),(R Z5635 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5692 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u126 Z1535 126),(R (R Z2716 u84 84) u124 124),(R Z5000 u124 124)⟩,⟨⟨(R u76 Z481 76),(R (R Z5852 u124 124) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1868 u99 99) u108 108),(R u121 Z2958 121),(R Z5172 u84 84)⟩,⟨⟨Z864,(R Z6484 u85 85),Z864,Z864⟩,(R Z2238 u108 108),Z3515,(R Z5410 u124 124)⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z7457 u16 16) u80 80) u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2544 121),Z3858,(R Z5558 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5736 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1605 u127 127),(R u126 Z2806 126),(R Z5076 u84 84)⟩,⟨⟨(R u76 Z574 76),(R Z5964 u4 4),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1924,(R u57 Z3032 57),(R Z5221 u127 127)⟩,⟨⟨Z915,(R Z6839 u4 4),Z915,Z915⟩,(R (R Z2320 u46 46) u61 61),Z3613,(R Z5433 u96 96)⟩,⟨⟨Z1336,Z7735,Z1336,Z1336⟩,Z2605,(R (R Z4184 u84 84) u124 124),(R (R Z5597 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5773 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1740,Z2855,(R (R Z5102 u84 84) u96 96)⟩,⟨⟨Z641,(R (R Z6174 u16 16) u80 80),Z641,Z641⟩,(R u57 Z2089 57),(R u126 Z3199 126),(R Z5325 u124 124)⟩,⟨⟨Z1076,(R Z6962 u6 6),Z1076,Z1076⟩,(R u126 Z2391 126),Z3712,(R Z5480 u127 127)⟩,⟨Z1381,(R Z2660 u99 99),(R Z4582 u124 124),(R (R Z5616 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5815 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1761,(R u57 Z2939 57),(R Z5133 u84 84)⟩,⟨⟨Z703,(R (R Z6316 u16 16) u80 80),Z703,Z703⟩,(R (R Z2161 u46 46) u58 58),(R u64 (R u62 Z3275 62) 64),Z5353⟩,⟨⟨(R u71 Z1165 71),(R (R (R Z7198 u16 16) u80 80) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2453 u127 127),Z3784,(R Z5514 u96 96)⟩,⟨Z1405,Z2677,(R Z4939 u96 96),(R Z5640 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5698,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 Z1546 126),Z2735,(R Z5034 u124 124)⟩,⟨⟨Z491,(R Z5858 u124 124),Z491,Z491⟩,Z1879,(R u121 Z2962 121),(R Z5180 u84 84)⟩,⟨⟨Z882,Z6592,Z882,Z882⟩,Z2244,Z3531,(R (R Z5417 u124 124) u127 127)⟩,⟨⟨(R u121 Z1280 121),Z7543,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2551 121),Z3863,(R Z5576 u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5748 u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u65 Z1692 65),(R u126 Z2813 126),(R Z5080 u84 84)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5980 u4 4),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1959,(R u121 Z3059 121),(R Z5242 u96 96)⟩,⟨⟨Z958,(R Z6884 u6 6),Z958,Z958⟩,Z2334,Z3647,(R Z5438 u96 96)⟩,⟨⟨Z1340,Z7775,Z1340,Z1340⟩,Z2611,(R Z4320 u96 96),(R Z5603 u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5781 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1746,(R Z2873 u127 127),(R (R Z5116 u84 84) u96 96)⟩,⟨⟨Z649,Z6212,Z649,Z649⟩,(R u121 Z2117 121),(R u126 Z3207 126),(R Z5340 u96 96)⟩,⟨⟨Z1113,(R (R Z6976 u6 6) u85 85),Z1113,Z1113⟩,Z2407,Z3735,(R Z5497 u124 124)⟩,⟨Z1389,(R Z2664 u99 99),(R Z4688 u124 124),(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5830 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u35 (R Z1787 u3 3) 35) u39 39),(R u57 Z2946 57),(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z6336 u16 16) u80 80) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2183 u108 108),(R u64 (R u62 Z3279 62) 64),Z5373⟩,⟨⟨Z1212,Z7280,Z1212,Z1212⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3801,(R Z5518 u96 96)⟩,⟨(R u76 Z1423 76),Z2681,(R Z4965 u127 127),(R (R Z5645 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5702,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1560,(R (R Z2744 u54 54) u61 61),(R Z5049 u124 124)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5862 u124 124) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,Z1909,(R u126 (R u121 Z2997 121) 126),(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z907,Z6712,Z907,Z907⟩,Z2253,Z3568,Z5423⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z7634 u24 24) u85 85),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2581 u54 54) u58 58),Z3875,(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5755,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1704 65),Z2825,(R Z5084 u84 84)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z6008 u4 4),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,Z1975,(R u64 Z3089 64),(R Z5276 u127 127)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z6937 u6 6) u16 16) u80 80),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2346,Z3675,(R (R Z5442 u96 96) u127 127)⟩,⟨Z1358,(R u35 Z2632 35),(R Z4420 u127 127),(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5794 u124 124),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,Z1753,(R u40 Z2884 40),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R (R (R Z677 u6 6) u30 30) u46 46),Z6272,(R (R (R Z677 u6 6) u30 30) u46 46),(R (R (R Z677 u6 6) u30 30) u46 46)⟩,(R u121 Z2125 121),(R u64 Z3219 64),(R Z5344 u96 96)⟩,⟨⟨Z1121,(R Z6995 u6 6),Z1121,Z1121⟩,Z2429,Z3753,(R Z5502 u127 127)⟩,⟨Z1393,Z2668,(R Z4722 u124 124),(R (R Z5630 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u76 Z467 76),(R Z5835 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u40 (R u35 Z1819 35) 40),(R u121 Z2950 121),(R Z5151 u84 84)⟩,⟨⟨Z811,(R (R Z6348 u16 16) u80 80),Z811,Z811⟩,(R Z2188 u108 108),Z3422,Z5383⟩,⟨⟨Z1235,(R (R (R (R Z7430 u16 16) u80 80) u85 85) u108 108),Z1235,Z1235⟩,Z2507,Z3823,(R Z5531 u127 127)⟩,⟨(R (R Z1469 u30 30) u61 61),Z2685,(R Z4982 u96 96),(R (R Z5650 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5671 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1497 u85 85),Z2704,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u76 Z478 76),(R Z5842 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1860,(R u121 Z2955 121),(R Z5158 u84 84)⟩,⟨⟨(R u65 Z851 65),Z6448,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2228,Z3445,(R Z5401 u124 124)⟩,⟨⟨(R u121 Z1268 121),(R (R (R Z7442 u16 16) u24 24) u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2538 121),Z3837,Z5552⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5707 u124 124) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1602 u96 96) u127 127),(R Z2770 u85 85),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u76 Z529 76),(R Z5870 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1921,(R u57 Z3022 57),(R (R (R Z5192 u84 84) u124 124) u127 127)⟩,⟨⟨(R Z912 u84 84),(R (R Z6829 u4 4) u24 24),(R Z912 u84 84),(R Z912 u84 84)⟩,Z2310,Z3591,(R Z5429 u124 124)⟩,⟨⟨Z1322,(R (R Z7727 u24 24) u108 108),Z1322,Z1322⟩,Z2590,(R Z4152 u84 84),(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5767 u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1726,(R (R Z2849 u23 23) u39 39),(R Z5096 u84 84)⟩,⟨⟨Z632,Z6108,Z632,Z632⟩,(R u40 (R Z2051 u39 39) 40),(R u126 (R u121 Z3157 121) 126),(R Z5305 u124 124)⟩,⟨⟨Z1032,(R Z6949 u6 6),Z1032,Z1032⟩,(R u126 Z2386 126),Z3707,(R Z5471 u124 124)⟩,⟨Z1373,Z2646,(R (R Z4468 u96 96) u127 127),(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5809 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1758,(R (R Z2928 u104 104) u128 128),(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R Z700 u80 80),(R (R (R Z6304 u16 16) u80 80) u85 85),(R Z700 u80 80),(R Z700 u80 80)⟩,Z2151,(R u64 (R u62 Z3266 62) 64),(R Z5349 u96 96)⟩,⟨⟨(R Z1127 u85 85),(R Z7119 u24 24),(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R Z2450 u127 127),Z3780,(R Z5509 u96 96)⟩,⟨Z1399,Z2674,(R (R Z4920 u84 84) u127 127),(R (R Z5636 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5693,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u126 Z1536 126),(R (R Z2717 u84 84) u124 124),(R Z5010 u124 124)⟩,⟨⟨(R u76 Z482 76),Z5854,(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R (R Z1869 u99 99) u104 104) u108 108),(R u121 Z2959 121),(R Z5173 u84 84)⟩,⟨⟨Z875,(R Z6492 u85 85),Z875,Z875⟩,(R (R Z2239 u99 99) u108 108),Z3519,(R Z5413 u124 124)⟩,⟨⟨(R u121 Z1276 121),(R (R Z7458 u16 16) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2547 121),Z3859,Z5559⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5737 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1659,(R u126 Z2807 126),(R Z5077 u84 84)⟩,⟨⟨(R u76 Z575 76),(R Z5968 u4 4),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u40 Z1925 40),(R u57 Z3033 57),(R Z5233 u124 124)⟩,⟨⟨(R Z916 u84 84),(R (R Z6844 u4 4) u108 108),(R Z916 u84 84),(R Z916 u84 84)⟩,Z2323,Z3620,(R Z5435 u96 96)⟩,⟨⟨Z1337,(R Z7764 u108 108),Z1337,Z1337⟩,Z2607,(R Z4248 u124 124),(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5774,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1741,Z2857,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨Z644,(R (R Z6176 u16 16) u80 80),Z644,Z644⟩,(R u57 Z2095 57),(R u126 Z3204 126),(R Z5326 u127 127)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z6963 u6 6),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,(R u126 Z2393 126),Z3713,(R Z5486 u124 124)⟩,⟨Z1384,Z2661,(R Z4584 u124 124),(R Z5617 u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5816 u124 124) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1763,(R u57 Z2940 57),(R Z5135 u84 84)⟩,⟨⟨(R Z704 u80 80),(R (R Z6318 u16 16) u80 80),(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R Z2162 u46 46) u58 58),(R u64 (R u62 Z3276 62) 64),Z5356⟩,⟨⟨(R u71 Z1172 71),(R Z7239 u24 24),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u40 Z2459 40),Z3786,(R Z5515 u96 96)⟩,⟨Z1407,Z2678,(R Z4950 u124 124),(R (R Z5641 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5699,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1547 u96 96),(R (R Z2740 u54 54) u61 61),(R Z5040 u124 124)⟩,⟨⟨Z493,(R Z5859 u127 127),Z493,Z493⟩,Z1898,(R u121 Z2963 121),(R (R Z5181 u84 84) u124 124)⟩,⟨⟨Z895,Z6672,Z895,Z895⟩,Z2245,Z3534,Z5419⟩,⟨⟨Z1282,Z7596,Z1282,Z1282⟩,Z2560,Z3864,Z5577⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5749 u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u65 Z1694 65),(R u126 Z2815 126),(R Z5081 u84 84)⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R Z5988 u4 4) u24 24),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,Z1968,(R u121 Z3060 121),(R (R Z5245 u96 96) u124 124)⟩,⟨⟨Z961,(R (R (R Z6902 u6 6) u16 16) u80 80),Z961,Z961⟩,Z2336,Z3651,(R Z5439 u96 96)⟩,⟨⟨Z1341,(R Z7804 u108 108),Z1341,Z1341⟩,Z2612,(R Z4368 u127 127),(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5784 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1749,(R Z2875 u127 127),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z650,Z6232,Z650,Z650⟩,(R u121 Z2119 121),(R u126 Z3208 126),(R Z5341 u96 96)⟩,⟨⟨Z1114,(R (R Z6991 u6 6) u24 24),Z1114,Z1114⟩,Z2413,Z3737,(R Z5498 u127 127)⟩,⟨Z1390,(R Z2665 u99 99),(R Z4702 u124 124),(R (R Z5623 u96 96) u124 124)⟩⟩,⟨⟨⟨Z436,(R Z5831 u127 127),Z436,Z436⟩,(R (R u35 (R Z1788 u3 3) 35) u39 39),(R u57 Z2947 57),(R (R Z5147 u84 84) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z6340 u16 16) u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2185 u108 108),(R u64 (R u62 Z3280 62) 64),Z5375⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z7296 u16 16) u24 24) u80 80),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3803,(R (R Z5519 u96 96) u124 124)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z2682,(R Z4977 u124 124),(R (R Z5646 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5703 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1566,Z2757,(R Z5052 u124 124)⟩,⟨⟨(R u76 Z522 76),(R Z5864 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1911,(R u126 (R u121 Z2998 121) 126),(R (R Z5186 u84 84) u127 127)⟩,⟨⟨Z908,(R (R (R Z6719 u4 4) u6 6) u85 85),Z908,Z908⟩,Z2254,Z3569,Z5424⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z7693 u24 24) u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2582 u54 54) u58 58),Z3881,(R Z5583 u127 127)⟩⟩,⟨⟨⟨Z292,Z5758,Z292,Z292⟩,(R Z1706 u99 99),Z2826,(R (R Z5086 u84 84) u124 124)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z6020 u4 4),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,(R Z1976 u104 104),(R u64 Z3090 64),Z5278⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z6942 u6 6) u16 16) u80 80) u108 108),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u126 Z2377 126),Z3677,(R Z5452 u124 124)⟩,⟨Z1363,Z2635,(R Z4448 u96 96),(R Z5609 u96 96)⟩⟩,⟨⟨⟨Z387,(R Z5795 u127 127),Z387,Z387⟩,Z1754,Z2908,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46),Z6284,(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46)⟩,(R u121 Z2126 121),(R u64 Z3220 64),(R Z5345 u96 96)⟩,⟨⟨(R Z1123 u85 85),(R (R Z6997 u6 6) u108 108),(R Z1123 u85 85),(R Z1123 u85 85)⟩,Z2432,Z3756,(R Z5504 u124 124)⟩,⟨Z1394,Z2669,(R (R Z4730 u124 124) u127 127),(R (R Z5631 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u76 Z469 76),(R (R Z5837 u124 124) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,(R u35 Z1820 35),(R u121 Z2951 121),(R Z5152 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6404 u85 85),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u35 Z2194 35),Z3425,(R Z5388 u124 124)⟩,⟨⟨(R u57 Z1239 57),(R (R (R Z7435 u16 16) u24 24) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2509 57),Z3824,(R Z5540 u124 124)⟩,⟨(R (R Z1470 u30 30) u61 61),Z2686,(R Z4984 u96 96),(R (R Z5651 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5679 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1498 u85 85),(R Z2713 u124 124),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u76 Z479 76),(R Z5850 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R (R Z1865 u99 99) u104 104) u108 108),(R u121 Z2956 121),(R (R Z5163 u84 84) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z6460 u85 85),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2236 u99 99) u108 108),Z3456,(R Z5402 u127 127)⟩,⟨⟨(R u121 Z1270 121),(R (R (R Z7443 u16 16) u24 24) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2541 121),Z3840,Z5556⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5715 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1603 u96 96) u127 127),(R u126 Z2800 126),(R Z5073 u84 84)⟩,⟨⟨Z535,(R (R Z5871 u124 124) u127 127),Z535,Z535⟩,Z1922,(R u57 Z3029 57),(R Z5207 u127 127)⟩,⟨⟨(R Z913 u84 84),(R (R Z6831 u4 4) u24 24),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2316 u46 46) u61 61),Z3593,(R Z5431 u96 96)⟩,⟨⟨Z1328,(R Z7731 u24 24),Z1328,Z1328⟩,Z2596,(R Z4168 u84 84),(R Z5592 u96 96)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5768,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1729,Z2852,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨Z635,(R (R Z6110 u16 16) u80 80),Z635,Z635⟩,Z2083,(R u126 Z3197 126),(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z6950 u6 6),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R u126 Z2388 126),Z3708,(R Z5472 u127 127)⟩,⟨Z1376,Z2648,Z4566,(R Z5614 u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5810 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1759,(R (R Z2929 u104 104) u128 128),(R (R (R Z5126 u84 84) u96 96) u127 127)⟩,⟨⟨(R Z701 u80 80),(R (R (R Z6308 u16 16) u24 24) u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R Z2157 u46 46) u58 58),(R u64 (R u62 Z3267 62) 64),(R (R Z5350 u96 96) u124 124)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7173 u16 16) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2451 u127 127),Z3782,(R Z5511 u96 96)⟩,⟨Z1401,Z2675,(R Z4935 u124 124),(R (R Z5637 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5695,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u126 Z1544 126),(R (R Z2718 u84 84) u124 124),(R Z5011 u127 127)⟩,⟨⟨Z485,(R Z5855 u124 124),Z485,Z485⟩,(R (R Z1870 u104 104) u108 108),(R u121 Z2960 121),(R (R Z5176 u84 84) u124 124)⟩,⟨⟨Z877,Z6536,Z877,Z877⟩,(R (R Z2240 u99 99) u108 108),Z3524,(R Z5414 u127 127)⟩,⟨⟨(R u121 Z1277 121),Z7529,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2548 121),Z3861,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5741 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u35 (R u1 Z1663 1) 35),(R u126 Z2809 126),(R Z5078 u84 84)⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R (R Z1949 u6 6) u46 46) u54 54),(R u57 Z3034 57),(R Z5236 u96 96)⟩,⟨⟨Z926,(R (R Z6852 u4 4) u108 108),Z926,Z926⟩,Z2325,Z3644,(R Z5436 u96 96)⟩,⟨⟨Z1338,Z7768,Z1338,Z1338⟩,Z2608,(R Z4264 u96 96),(R Z5599 u96 96)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5776,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1743,Z2858,(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z646,(R Z6188 u85 85),Z646,Z646⟩,(R u121 Z2112 121),(R u126 Z3205 126),(R Z5338 u124 124)⟩,⟨⟨(R (R (R Z1101 u6 6) u30 30) u54 54),(R Z6965 u6 6),(R (R (R Z1101 u6 6) u30 30) u54 54),(R (R (R Z1101 u6 6) u30 30) u54 54)⟩,(R u126 Z2394 126),Z3715,(R Z5487 u127 127)⟩,⟨Z1387,(R Z2662 u99 99),Z4652,(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5826 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1764,(R u57 Z2941 57),(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z6328 u16 16) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2171,(R u64 (R u62 Z3277 62) 64),(R Z5361 u124 124)⟩,⟨⟨(R u71 Z1174 71),(R Z7245 u24 24),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u64 (R u40 Z2471 40) 64),Z3787,(R Z5516 u96 96)⟩,⟨Z1409,Z2679,(R Z4951 u127 127),(R (R Z5642 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5700 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1554,(R (R Z2741 u54 54) u61 61),(R Z5041 u127 127)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5860 u124 124),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,Z1902,(R u121 Z2964 121),(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z897,(R Z6696 u108 108),Z897,Z897⟩,Z2248,Z3563,Z5420⟩,⟨⟨Z1288,Z7610,Z1288,Z1288⟩,Z2563,Z3866,(R Z5579 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5752 u124 124) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1695 65),(R u126 Z2816 126),(R Z5082 u84 84)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z5992 u4 4),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,(R Z1971 u104 104),(R (R Z3069 u124 124) u127 127),(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R Z964 u84 84),(R (R Z6906 u6 6) u24 24),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2342,Z3672,(R Z5440 u96 96)⟩,⟨Z1349,Z2613,(R Z4372 u96 96),(R (R Z5606 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5786 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1750,(R Z2877 u127 127),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z651,(R (R Z6236 u16 16) u80 80),Z651,Z651⟩,(R u121 Z2121 121),(R u126 Z3209 126),(R Z5342 u96 96)⟩,⟨⟨Z1116,(R Z6992 u6 6),Z1116,Z1116⟩,(R (R Z2423 u15 15) u39 39),Z3738,Z5499⟩,⟨Z1391,Z2666,(R Z4704 u124 124),(R (R Z5624 u96 96) u127 127)⟩⟩,⟨⟨⟨Z440,(R Z5833 u124 124),Z440,Z440⟩,(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5148 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z6342 u16 16) u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2186 u108 108),Z3337,(R Z5380 u124 124)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z7303 u16 16) u80 80) u108 108),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z3805,(R (R Z5520 u96 96) u127 127)⟩,⟨Z1461,Z2683,(R Z4978 u127 127),(R (R Z5648 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5704 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1591,Z2766,(R Z5054 u124 124)⟩,⟨⟨(R u76 Z523 76),(R Z5866 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,Z1914,(R u57 Z3019 57),(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z909,(R (R (R Z6783 u4 4) u16 16) u80 80),Z909,Z909⟩,Z2256,Z3570,Z5425⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z7697 u24 24),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2584 u58 58),(R Z4128 u84 84),(R Z5584 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5759 u124 124),Z293,Z293⟩,Z1712,Z2827,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨Z599,(R Z6024 u4 4),Z599,Z599⟩,(R u71 Z2018 71),(R Z3095 u58 58),(R Z5290 u124 124)⟩,⟨⟨Z979,(R (R (R Z6944 u6 6) u16 16) u80 80),Z979,Z979⟩,(R u126 Z2380 126),Z3679,(R Z5453 u127 127)⟩,⟨Z1365,Z2640,(R (R Z4462 u96 96) u124 124),(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5796,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1755,Z2911,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z683,Z6292,Z683,Z683⟩,(R u121 Z2128 121),(R u64 Z3221 64),(R Z5346 u96 96)⟩,⟨⟨(R Z1124 u85 85),(R Z7003 u6 6),(R Z1124 u85 85),(R Z1124 u85 85)⟩,Z2434,Z3763,(R Z5505 u127 127)⟩,⟨Z1395,Z2670,(R (R Z4732 u124 124) u127 127),(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u76 Z470 76),Z5839,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u40 (R u35 Z1823 35) 40),(R u121 Z2952 121),(R Z5154 u84 84)⟩,⟨⟨(R u65 Z840 65),Z6416,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2196,Z3427,(R Z5389 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R (R (R Z7436 u16 16) u24 24) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2512 57),Z3830,(R Z5549 u124 124)⟩,⟨(R (R Z1472 u30 30) u61 61),Z2693,(R Z4985 u96 96),(R (R (R Z5652 u96 96) u124 124) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17542 ok17542)
