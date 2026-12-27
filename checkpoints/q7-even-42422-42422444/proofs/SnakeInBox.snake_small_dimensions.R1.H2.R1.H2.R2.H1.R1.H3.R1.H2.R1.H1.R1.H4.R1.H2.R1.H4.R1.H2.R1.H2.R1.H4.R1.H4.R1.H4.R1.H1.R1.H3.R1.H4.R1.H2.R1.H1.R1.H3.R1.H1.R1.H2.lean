import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8560117997202043240474) (lf 57349)) (node (lf 1351717) (lf 1117021359777448042) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 9150548936441364922432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 666607513789169672) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 352267) (lf 3391859) (lf 828752496758816804) (lf 352267)) (node (lf 129205167038635) (lf 8855401011470265925660) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455107) (lf 8855464088253328293964) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071985919098699946) (lf 7305739390291907379208) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 96766755176584) (lf 864791193073483830) (lf 882802288551772208) (lf 96766755176584)) (node (lf 106114751766673) (lf 9150566939844758159404) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 1103475376321282056) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 891789696731185164) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 6845693963) (lf 1071965570347958342) (lf 102815008792731)) (node (lf 34638576050203) (lf 9150666024534118629430) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 1103475378200330276) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 882786896194338836) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3391829) (lf 91263626166304) (lf 1138823)) (node (lf 125355869642884) (lf 7084369465202851627036) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878448541828) (lf 954875276826345544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365639) (lf 6125012661583527231496) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112709673787525) (lf 85770966892555) (lf 1044925280483409956) (lf 112709673787525)) (node (lf 1351104630041640972) (lf 8043600165833586163756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104516) (lf 8634103163766457532500) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943823) (lf 7453376393276635529224) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946329107) (lf 864793387331960843) (lf 972878680487870520) (lf 1946329107)) (node (lf 12282388643) (lf 864791188845625398) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 1103473177566429196) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376365244) (lf 7305739392490930634764) (lf 16376365244) (lf 16376365244))) (node (node (lf 1279039888305635348) (lf 1117004865827602439) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559197) (lf 1116994970222919738) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 1103483075587145776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 6272631657866327261206) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 891820483057057824) (lf 1409392645)) (node (lf 3825606695) (lf 8855274910680699322396) (lf 3825606695) (lf 3825606695)) (node (lf 117661100425350) (lf 1026938369496236104) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274569) (lf 6493992579054663139336) (lf 7047274569) (lf 7047274569))) (node (node (lf 647199) (lf 963856091224653852) (lf 8191183122324250886182) (lf 647199)) (node (lf 846773498580074636) (lf 8855301941074556616748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 9150611998930776129622) (lf 5436465223) (lf 5436465223)) (node (lf 16175136944) (lf 6124985642184786214924) (lf 16175136944) (lf 16175136944))) (node (node (lf 10671546515) (lf 105557948628999) (lf 8560262128882793775160) (lf 10671546515)) (node (lf 65425170161703) (lf 1053942375476953142) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 1103489670777962516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 117656804704342) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8855491099955487916090) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576312102422429726) (lf 1103490773510832196) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178801) (lf 8560172038198548529174) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3424615) (lf 7453232293481722200100) (lf 73735)) (node (lf 10920940896786848202788) (lf 85768752660508) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57730333745221) (lf 136347495743560) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355549880548) (lf 7969741112153366380552) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1695919) (lf 864785690750451723) (lf 972868784883367974) (lf 1695919)) (node (lf 16040452267) (lf 7896161321232462676012) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 9150666044325327929434) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 675616915288408076) (lf 1859763) (lf 1859763))) (node (node (lf 14564139145) (lf 1080969471201902603) (lf 8191246189211708604484) (lf 14564139145)) (node (lf 4362543159) (lf 963870382661222454) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 1103472078994309146) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 6125057704176870785044) (lf 3162383) (lf 3162383))) (node (node (lf 1297071879269629968) (lf 1080989264223535204) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13356277955) (lf 918839883945574464) (lf 13356277955) (lf 13356277955)) (node (lf 1802456) (lf 5682227753418909384712) (lf 1802456) (lf 1802456)) (node (lf 3162431) (lf 6789140494130157486106) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 7305793443383040573466) (lf 548869)) (node (lf 368677) (lf 6715389547731715719196) (lf 368677) (lf 368677)) (node (lf 97926090784102505085681668) (lf 8855419045659984740416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727093284) (lf 7305577260705321746440) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1400971) (lf 3539315) (lf 891802890870964260) (lf 1400971)) (node (lf 8633859947400709554314) (lf 9150566931048665137180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 9150639015030982262860) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897071) (lf 8781478916191355863048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 954863182198259723) (lf 999895880608235568) (lf 1812127763)) (node (lf 864788446912544912) (lf 1116987273641771052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 1103489669972656136) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 6272631652368769122316) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073901723) (lf 131950455947336) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414162721943142426) (lf 7896071256936496496698) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 50033349713947) (lf 1103489671851704356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 8560181044298291658772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3539285) (lf 1071947978161569824) (lf 1204363)) (node (lf 6912598055) (lf 7896026204447548293148) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 112157031759944) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 693629114774667272) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 9060532235) (lf 7231889380094826070054) (lf 95118293049477)) (node (lf 97318390292621) (lf 837764093523214380) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1080980466318491732) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211049) (lf 8560181037701221892104) (lf 7584211049) (lf 7584211049))) (node (node (lf 5704425477) (lf 954865381221548043) (lf 7453367412465659838520) (lf 5704425477)) (node (lf 837769598262853778) (lf 8043645207327418089526) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406036) (lf 1103490769752735756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2015454) (lf 1044912086343729164) (lf 2015454) (lf 2015454))) (node (node (lf 86322065875085) (lf 963886874261880843) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 8412670162993851039802) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 1103489673193881656) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 8560027923010472411158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 1044943972181000224) (lf 4630683653)) (node (lf 7046897703) (lf 7822284264148849655836) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964805) (lf 1117010363385823304) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 7453223270889304653832) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187975) (lf 85770967498780) (lf 91264834322470) (lf 1187975)) (node (lf 4228259887) (lf 963864884029227052) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8855491115348650704982) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 666609714825691148) (lf 811091) (lf 811091))) (node (node (lf 14429708439) (lf 918839882200645643) (lf 107757508788286) (lf 14429708439)) (node (lf 101717107957911) (lf 8633995060882726027318) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1103512760522489876) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1117010363385823243) (lf 6375596059) (lf 6375596059)) (node (lf 4362543137) (lf 954868679756546112) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 134703462613062) (lf 1827031) (lf 1827031)) (node (lf 3473717) (lf 747682203089240090) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3391851) (lf 8781397866791225835556) (lf 1122439)) (node (lf 1400875) (lf 918820092736274460) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 7896161338824648720460) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 7231889363602151653384) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 954857684640038923) (lf 7305739408983605051434) (lf 2214731789)) (node (lf 3288719405) (lf 8634031084182186917932) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226405969936) (lf 9150639028225121796196) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007269) (lf 6789095450437302304780) (lf 2007269) (lf 2007269))) (node (node (lf 118759605059720) (lf 1116998270033264704) (lf 972885277557784644) (lf 118759605059720)) (node (lf 8120639543) (lf 981884781170737206) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 134701583253536) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 6789149498030877360148) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 128649974824971) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 7896161332227578953792) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 6272523563778688778248) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 6789149501329412243482) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 8560181047596826542106) (lf 548875)) (node (lf 6778363941) (lf 7822194192156302082076) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311491) (lf 8855464081656258527296) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867797004484) (lf 6124994647185017716744) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 24740957888517) (lf 3449251) (lf 7969876235535350530084) (lf 24740957888517)) (node (lf 1417261) (lf 1116978477548748828) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 8634040113371674230868) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143666798638) (lf 972852292208803848) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 7969876242132420296752) (lf 14161191059)) (node (lf 1080969475564863632) (lf 7084387493895012302902) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 1103503963624030216) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 6789149493632830849036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539944263818) (lf 136348502523976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103366643826842) (lf 918836583665827898) (lf 103366643826842) (lf 103366643826842)) (node (lf 1558295504352788506) (lf 1103500666968145956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 1044916484390387732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3490135) (lf 96762392346656) (lf 1597587)) (node (lf 95668720124038) (lf 8633895967397272535068) (lf 95668720124038) (lf 95668720124038)) (node (lf 56630687899719) (lf 963886874261880904) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 828737101985218568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 819740903416971292) (lf 792724799251415078) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 864785691287486508) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960038027460) (lf 9150666041026793046100) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856716849) (lf 999873890375827464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295474325) (lf 1026922976333217803) (lf 891813886658396216) (lf 14295474325)) (node (lf 1387139474911428628) (lf 8855301946572114755638) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 48934106587159) (lf 1103509461450686476) (lf 48934106587159) (lf 48934106587159)) (node (lf 925761) (lf 8560181039900245147660) (lf 925761) (lf 925761))) (node (node (lf 990878240020267148) (lf 116555078336523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576148511) (lf 963872581684478010) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 1103500668310323256) (lf 1810637) (lf 1810637)) (node (lf 3309867) (lf 8560036930209727168534) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 127550328799264) (lf 13221568645)) (node (lf 7046832165) (lf 8633941003393546321948) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874311) (lf 1080983764853276744) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 6272640657369000624136) (lf 7584161865) (lf 7584161865))) (node (node (lf 1302667) (lf 1080949681804935196) (lf 7453367402570055188518) (lf 1302667)) (node (lf 7449468971) (lf 1053936877918814252) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 8634103167064992415834) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 666609716033650700) (lf 2023669) (lf 2023669))) (node (node (lf 10134659209) (lf 981890277923356683) (lf 108857020432446) (lf 10134659209)) (node (lf 135801968320663) (lf 8043735279319965663286) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1103483073842315286) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 747678904554356756) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 1053962168901124186) (lf 10671579287) (lf 10671579287)) (node (lf 12953551032) (lf 105559961960512) (lf 12953551032) (lf 12953551032)) (node (lf 122610245099679) (lf 1103509465611436106) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 882790193923620890) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3539307) (lf 792723698531827748) (lf 1122313)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 792708305369038856) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 94567328956460) (lf 8560172049193664806954) (lf 3288473609)) (node (lf 3288702993) (lf 8412679162496524402732) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 693631313797922828) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397651) (lf 116553870278667) (lf 8560289157077627813956) (lf 32437539397651)) (node (lf 8120705081) (lf 1026920777444524086) (lf 8120705081) (lf 8120705081)) (node (lf 14564384981) (lf 134703462531104) (lf 14564384981) (lf 14564384981)) (node (lf 3227925) (lf 7969741118750436147220) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 136347495743495) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8634031095177303195712) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7231916395095520575514) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 891802890870751264) (lf 1138821)) (node (lf 125355869642914) (lf 8633850931400998748188) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311429) (lf 1116998268758048832) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391796839) (lf 7305586267904576503816) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 7969885242734605287460) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 8634058127770183745620) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 7969876220142187741192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 1080963975456096310) (lf 8560181059691454447664) (lf 12013756563)) (node (lf 417827) (lf 8412553067204515938358) (lf 417827) (lf 417827)) (node (lf 1531270608053633044) (lf 1103464381473275916) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121530463204868280) (lf 792710505600253964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236565) (lf 1026932871938015243) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 1026922976333332538) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 1103483074916057126) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 82467533094934) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3359067) (lf 972878680487821344) (lf 872488965)) (node (lf 3288653861) (lf 7527109337371195686940) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768226848774) (lf 1053958868151468104) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 74772159660040) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046286980775231620) (lf 85771235688476) (lf 7305739406784581795878) (lf 7527046286980775231620)) (node (lf 846773498580123812) (lf 8043645201829859950636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 9150566962934502342742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192074417) (lf 5534689831825006821388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256632915856606773254) (lf 1080966172666970123) (lf 909828285167910968) (lf 10256632915856606773254)) (node (lf 34638441930791) (lf 963870381587365942) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 1103472078591655956) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 6051207677487115059220) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651824268) (lf 1117009263874179083) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11732412989545260630046) (lf 9150566947541339553850) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 134703328297022) (lf 14832738461) (lf 14832738461)) (node (lf 3440941) (lf 8560117995003019984918) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 3825606665) (lf 954848888547246108) (lf 3825606665) (lf 3825606665)) (node (lf 57729259986953) (lf 1080989262411497544) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880548) (lf 7231871349203642138632) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 7453376409769309945894) (lf 1433735)) (node (lf 11879702699) (lf 918828888829296684) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1080983764853375066) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 14564139159) (lf 105559961894923) (lf 1044953867785797694) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 8855392018564662329398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 134700241387542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 882786895388737556) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808796176) (lf 1117012563684425818) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 14899970264) (lf 134706147213392) (lf 14899970264) (lf 14899970264)) (node (lf 3440955) (lf 972862187813208090) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79174032212100) (lf 3342703) (lf 7969786163542802956324) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 792708306576998408) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 1116987274648551468) (lf 7231952435987167510576) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 9150548925446248644652) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 1103466580228128776) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 765688905285763084) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 117657073008712) (lf 8781560015069509140550) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1080963973644075062) (lf 16711688377) (lf 16711688377)) (node (lf 1777879) (lf 134705073340448) (lf 1777879) (lf 1777879)) (node (lf 3277079) (lf 7231952420594004721684) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 1080992562758418538) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 8412679173491640680512) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7231952423892539605018) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 8781478926086960513050) (lf 90117)) (node (lf 303139) (lf 1117024657037197319) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 8412697187890150195264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 6124985639985762959368) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 614411) (lf 3424627) (lf 7969822192339821985828) (lf 614411)) (node (lf 129205167055019) (lf 9150548916650155622428) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 7453313342881852227592) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 864791188308672523) (lf 891809487940730928) (lf 1204243)) (node (lf 132504104607917) (lf 1026915279886385196) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 1103478674856214536) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 76971182915596) (lf 2023607) (lf 2023607))) (node (node (lf 102814874558611) (lf 9328967752) (lf 8560262136579375169606) (lf 102814874558611)) (node (lf 32439015923739) (lf 864793387868880954) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040025) (lf 1103478676735262756) (lf 2040025) (lf 2040025)) (node (lf 3244315) (lf 8191237155624174780436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3424597) (lf 891803990382395424) (lf 1204359)) (node (lf 1368103) (lf 819740898920677404) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 963882476215304264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365607) (lf 7231817306008113594376) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293082253) (lf 105562176487435) (lf 6494019617145101828134) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 8412535047308448284716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495239061920104460) (lf 8855464092651374805076) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943791) (lf 891787498379329544) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704425491) (lf 864793392365174842) (lf 1044936275599540280) (lf 5704425491)) (node (lf 12282388627) (lf 7527136373262611120182) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1103475376589717516) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577847519) (lf 7453313345080875483148) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305635340) (lf 1117004865827602443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684992669) (lf 7822338323837052616762) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 1103489672657010736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 6789140491931134230550) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 107757508788256) (lf 2483134469)) (node (lf 3288653833) (lf 9150422815860589019164) (lf 3288653833) (lf 3288653833)) (node (lf 117661570228358) (lf 117654589980744) (lf 117661570228358) (lf 117661570228358)) (node (lf 62129454227529) (lf 6789140484234552836104) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647215) (lf 981870486713761803) (lf 8560118003799113007142) (lf 647215)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1053959967663243350) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 6272559594774731063308) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 105562176553024) (lf 8560289150480558047288) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 1080963973643829302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 1103492969312894996) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 6789095454835348815892) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 117654589980683) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 9150639005135377612858) (lf 4362592305) (lf 4362592305)) (node (lf 1576312102153994270) (lf 134703328395332) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375413) (lf 891795194960723990) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3457383) (lf 747687703466000420) (lf 188423)) (node (lf 10920940896786177097736) (lf 1053928081825792028) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933166948361) (lf 1080992560946430024) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 864785695783780396) (lf 1044926379995037734) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 8043735273822407524396) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1080989262411513956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 101165137297544) (lf 1080969473014235200) (lf 8560181070686570725444) (lf 101165137297544)) (node (lf 466999) (lf 8634040096878999814198) (lf 466999) (lf 466999)) (node (lf 1777753) (lf 1103490770692259866) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535))) (node (node (lf 1297071879269613584) (lf 1117018059967332359) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 13624713411) (lf 8633995066380284166208) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 630578716770140168) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 738675005445144602) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 882790194729222170) (lf 155655)) (node (lf 6778363941) (lf 7084324429206577840156) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 9150566950839874437184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425541) (lf 666607517010395144) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 3252619) (lf 1044925280483262500) (lf 1663115)) (node (lf 8633913991695816810634) (lf 8855464061865049227292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 9150666036628746534988) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833871) (lf 882780298319216648) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10134659219) (lf 981884780365135883) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 1080969475564880044) (lf 8855491092258906521644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8043744303020015894674) (lf 1103490769484300296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 738667308863750156) (lf 8121032761) (lf 8121032761))) (node (node (lf 120409073868947) (lf 131948912115723) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 8633941019886220738618) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224275530) (lf 1103490771363348516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391773) (lf 909808493958610964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3359063) (lf 891806189405683744) (lf 1335435)) (node (lf 6912663591) (lf 8043600157037493141532) (lf 6912663591) (lf 6912663591)) (node (lf 47833655337027) (lf 1053954470104891464) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214755541699262988326) (lf 738665108095631368) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112710479093893) (lf 774704900767711243) (lf 6789194543922755797030) (lf 112710479093893)) (node (lf 103915460059301) (lf 8412553061706957799468) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1117009263874326612) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 8781541966586139164680) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981046450943836164) (lf 954865384912748602) (lf 882806687403638840) (lf 10182981046450943836164)) (node (lf 3825508373) (lf 8412580088802280210486) (lf 3825508373) (lf 3825508373)) (node (lf 9003002017000365523092) (lf 1103492968776024076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1949918) (lf 7305793435686459179020) (lf 1949918) (lf 1949918))) (node (node (lf 103914386186381) (lf 981901273039798283) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244511) (lf 8855392020763685584954) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853197) (lf 1103490772705525816) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 6789149499130388987926) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1071965570347876384) (lf 9463472261)) (node (lf 7046750217) (lf 7896071240443822080028) (lf 7046750217) (lf 7046750217)) (node (lf 57729259987013) (lf 1026940568519524424) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 738665111048454152) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302673) (lf 85771235934236) (lf 999890383050096678) (lf 1302673)) (node (lf 7449485359) (lf 981879282807144492) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 9150639020528540401750) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7231790286609372577804) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 918839886428602432) (lf 972885277557686334) (lf 14429905047)) (node (lf 101717107859607) (lf 8855355989767643299894) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 134700240994326) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 693635711844433940) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1117010364661170262) (lf 4228112407) (lf 4228112407)) (node (lf 4362477601) (lf 963875879145504832) (lf 4362477601) (lf 4362477601)) (node (lf 1827023) (lf 1103509465343000646) (lf 1827023) (lf 1827023)) (node (lf 3506485) (lf 765696601867157530) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3441003) (lf 6789167521225479897124) (lf 1237127)) (node (lf 32438747504683) (lf 9150503880653881835548) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 8043735291414593568844) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545428901930) (lf 7305676339897124077576) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 7453313361573549899818) (lf 3288473613)) (node (lf 4362477615) (lf 8855392013067104190508) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 9150666049822886068324) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 693631312589963276) (lf 2007253) (lf 2007253))) (node (node (lf 118759605043336) (lf 112155286896647) (lf 999906875724660804) (lf 118759605043336)) (node (lf 532537) (lf 8634058111277509328950) (lf 532537) (lf 532537)) (node (lf 66526426865737) (lf 134702522892320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7231871355800711905300) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 128652189450342) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8043735284817523802176) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 6493884492663606050824) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 8560199061995336056858) (lf 548883)) (node (lf 125905692565667) (lf 7895981168451274506268) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 9150611986836148224064) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099005867797004452) (lf 6493929528659879837704) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 42333143932933) (lf 3473785) (lf 8560172045895129923620) (lf 42333143932933)) (node (lf 26941055131685) (lf 8855491083462813499420) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 8855401042256591503444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143398363182) (lf 999873890375680008) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 1053942377423388726) (lf 7453376415266868084784) (lf 10403111059)) (node (lf 1466419) (lf 837769591081353270) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 1103509461182251016) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521933528) (lf 7305658327697637818380) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8043618171440365453450) (lf 136347495497739) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643761306) (lf 954865381221662778) (lf 103366643761306) (lf 103366643761306)) (node (lf 122610379350219) (lf 1103503965503078436) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 693636808134836246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3178841) (lf 972874282441244704) (lf 1597603)) (node (lf 100066766635142) (lf 8855256896282189807644) (lf 100066766635142) (lf 100066766635142)) (node (lf 56630687883331) (lf 981901273039798344) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 74770951700488) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 837755301926486044) (lf 8560081975002093977638) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 7527136367765052981292) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 8412697199984778100822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454063665) (lf 1044909887320621064) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408773) (lf 102261426962443) (lf 7969885253729721565240) (lf 14295408773)) (node (lf 169328146415636) (lf 9150449851752004452406) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232775721031) (lf 1103512759985618956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7969903243938975268876) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 1053958868151468043) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96111964126363120197550110) (lf 8855401027962940342330) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810589) (lf 1103503966845255736) (lf 1810589) (lf 1810589)) (node (lf 3326251) (lf 7305703369191469744150) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 1044953867785797664) (lf 10000375941)) (node (lf 3825508361) (lf 8855301932278463594524) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453641) (lf 1117012562409111624) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 6494001586253917896712) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 1116978477548142599) (lf 882796791798988838) (lf 1433739)) (node (lf 4228243495) (lf 1080958476085690412) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8855464095949909688410) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 7969660049559096819724) (lf 2007267) (lf 2007267))) (node (node (lf 14563860629) (lf 981890281211904064) (lf 972886377069330494) (lf 14563860629)) (node (lf 828762948696850582) (lf 8412670160794827784246) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976533143) (lf 134700241240086) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 765693303332274196) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 1080983764853276683) (lf 14966579355) (lf 14966579355)) (node (lf 12953551024) (lf 1053947873035092032) (lf 12953551024) (lf 12953551024)) (node (lf 14967038159) (lf 134704670638160) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 891797393312579610) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899086345) (lf 3162479) (lf 7305703376888051138596) (lf 4899086345)) (node (lf 58827831861283) (lf 954848889755303964) (lf 58827831861283) (lf 58827831861283)) (node (lf 50033081294923) (lf 9150539935839179931724) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962027) (lf 7231916385199915925512) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 1053936877918584843) (lf 7453376411968333201450) (lf 5435957257)) (node (lf 7583703085) (lf 963864885103083564) (lf 7583703085) (lf 7583703085)) (node (lf 5839151171) (lf 1103458883646619656) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 7969687071156861091852) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 116557561364552) (lf 8781695121958818873412) (lf 50031738724379)) (node (lf 12953526455) (lf 8855464076158700388406) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 134703730999328) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 8560036929110215540756) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 136348502524006) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 8855392024062220468288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7453115184498247565320) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7305703371390492999706) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 90165322481696) (lf 1204357)) (node (lf 1026915284114751620) (lf 8855211860285916020764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 8855491103254022799424) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 675614716265152520) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 8560181053094384680996) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 819749695013699628) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 8855419056655101018196) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 8191237149027105013768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 8560199074089963962416) (lf 14161240211)) (node (lf 417811) (lf 8633913996089433210934) (lf 417811) (lf 417811)) (node (lf 1531272257522401300) (lf 1103466580496564236) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 7969786150348663422988) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 112157031759883) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 102261427077178) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 1103490771497566246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 891795194289324054) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1044936275599491104) (lf 1409359877)) (node (lf 3825524773) (lf 8412553052910864777244) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821735768159698950) (lf 1080980466318344264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161895) (lf 999873890375434248) (lf 7584161895) (lf 7584161895))) (node (node (lf 253969) (lf 918820095219302428) (lf 7453313359374526644262) (lf 253969)) (node (lf 792728653582860428) (lf 8412580083304722071596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960037978252) (lf 1026938369630568534) (lf 120960037978252) (lf 120960037978252)) (node (lf 16175186152) (lf 5682263784414951669772) (lf 16175186152) (lf 16175186152))) (node (node (lf 10256777031044682629126) (lf 1080966174479351866) (lf 8560199078488010473528) (lf 10256777031044682629126)) (node (lf 31339772698647) (lf 981884780365283382) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 1103475377126588436) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 7231799298206673846292) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8855464078357723643962) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 134703462531134) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 8781478923887937257494) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 747687702258040868) (lf 13221666949)) (node (lf 7046897713) (lf 963856087936204828) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852101) (lf 1117018059967332424) (lf 48933703852101) (lf 48933703852101)) (node (lf 16108036324) (lf 7305658325498614562824) (lf 16108036324) (lf 16108036324))) (node (node (lf 1695879) (lf 819749693805658123) (lf 891803991053746214) (lf 1695879)) (node (lf 11879702695) (lf 8633995055385167888428) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1117012562409209946) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 5682272791614206427148) (lf 2023635) (lf 2023635))) (node (node (lf 12416360585) (lf 105562445234240) (lf 7453376426261984362564) (lf 12416360585)) (node (lf 1107986675685179542) (lf 9150539923744552026166) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8191327264458147414166) (lf 1103509462121775126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 891794094777696276) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836638056464) (lf 125353654534244) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4765294659) (lf 7896125303430559924288) (lf 4765294659) (lf 4765294659)) (node (lf 14899970264) (lf 1103509466550960216) (lf 14899970264) (lf 14899970264)) (node (lf 3473723) (lf 6125057707475405668378) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3457393) (lf 8560081973902582349860) (lf 1138699)) (node (lf 102816082665643) (lf 8043744272225569259548) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 981896875798642764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 8560081958509419560968) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9731940489) (lf 1116987273641295883) (lf 7305739412282139934768) (lf 9731940489)) (node (lf 106114751783085) (lf 981879283612598316) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 134699301470216) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 828739301008474124) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 119856096297032) (lf 972886377069412422) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 1116992771199909942) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885015) (lf 134705744511008) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 8560117993903508357140) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 1117021358502264839) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 963875880219361344) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139264581) (lf 8781280757807751200776) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227975) (lf 7305739400187512029210) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 891797393312825370) (lf 155653)) (node (lf 6778298403) (lf 1117024657037197323) (lf 6778298403) (lf 6778298403)) (node (lf 55530505150469) (lf 981890278728876096) (lf 55530505150469) (lf 55530505150469)) (node (lf 13134550210374361710628) (lf 666607515802435592) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1155211) (lf 3473779) (lf 8560118002699601379364) (lf 1155211)) (node (lf 129205167022243) (lf 981870487519576092) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 1080976068271980620) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 828737103596027912) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 100064618414134) (lf 96762392461360) (lf 1543675923)) (node (lf 132503030833297) (lf 8855464070661142249516) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1103483072902791176) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 972854491231813644) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 128652189450312) (lf 999910174259544138) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 7527136375461634375738) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 1103483074781839396) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 891794095449096212) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3473749) (lf 91264834125856) (lf 1335431)) (node (lf 6912532515) (lf 7527091322972686172188) (lf 6912532515) (lf 6912532515)) (node (lf 8412670172895966150788) (lf 981896874993221704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 7305604282303086018568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 112159246352395) (lf 6789167522324991524902) (lf 112710479126669)) (node (lf 97318390292645) (lf 8855256905078282829868) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495237412451287052) (lf 9150611997831264501844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913600174) (lf 7969885227341442498568) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1946329093) (lf 102263910105146) (lf 1071957873766416440) (lf 1946329093)) (node (lf 12550824099) (lf 7822284278442500816950) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1103483073171226636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510730462) (lf 828739302619283468) (lf 16510730462) (lf 16510730462))) (node (node (lf 1279038238836817932) (lf 1117004867103031372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864795044787617948) (lf 9150503897146556252218) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 990912328639266970) (lf 1103509463866605616) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424553) (lf 7231862349700968775702) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 909835981346619424) (lf 4630618117)) (node (lf 7046832167) (lf 864776895194464284) (lf 7046832167) (lf 7046832167)) (node (lf 963883583311200390) (lf 1053959967663112264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161893) (lf 738665109840494600) (lf 7584161893) (lf 7584161893))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 8781478932684030279718) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 918828887084433452) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1080981565830119510) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 6493920523659648335884) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 105557948629003) (lf 8781695115361749106744) (lf 14429642899)) (node (lf 93696104703966975552176150) (lf 1116992771199664182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 134700107169812) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 693635710636474388) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1053959969877868630) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 9150666026733141884986) (lf 4362592289) (lf 4362592289)) (node (lf 14967070935) (lf 1103500669115629636) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 1044917583902015510) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3539303) (lf 7969741127546529169444) (lf 319495)) (node (lf 10920940896786848202760) (lf 1080949679992668188) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259970569) (lf 1117021358502264904) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 8781397851398063046664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 94567328710700) (lf 8560289140584953397286) (lf 1187857)) (node (lf 1071953480082866342) (lf 8412670155297269645356) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12396716465226540220432) (lf 1117018059967348836) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1108019663920054450) (lf 6125012663782550487052) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118757323341960) (lf 1116998269764829248) (lf 909834882237677636) (lf 118757323341960)) (node (lf 8120639543) (lf 9150548930943806783542) (lf 8120639543) (lf 8120639543)) (node (lf 48934106603593) (lf 134700509823002) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 738671708118220820) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8855355995265201438784) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 6051162634893771505672) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 8560027925209495666714) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 8560172040397571784730) (lf 548871)) (node (lf 303109) (lf 774704902646890524) (lf 303109) (lf 303109)) (node (lf 97926681115943860034904068) (lf 1026926275002662976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425509) (lf 5682272789415183171592) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3375481) (lf 7305793448880598712356) (lf 1155085)) (node (lf 8633913990596238000266) (lf 9150611967044938924060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 8043744303011894837332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 891787497708175368) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 7453367408067613327408) (lf 10403094675)) (node (lf 1080961229026328720) (lf 9150638997438796218412) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 1103492968507588616) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 7453223273088327909388) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6862900449933387776138) (lf 131950724382792) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 8855301948771138011194) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 1103492970386636836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 7969903248337021779988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3408215) (lf 891809487940616224) (lf 1597579)) (node (lf 30239724199971) (lf 8412535038512355262492) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 1080976068271767624) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118569510) (lf 747672307484590088) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112711552835717) (lf 774704907143184412) (lf 792724798043455526) (lf 112711552835717)) (node (lf 95119232770189) (lf 8855274919476792344620) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 8855491114249139077204) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211025) (lf 909801896888844296) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312403) (lf 963872584167505978) (lf 8560172056890246201400) (lf 10537312403)) (node (lf 169328549183524) (lf 864791190858891318) (lf 169328549183524) (lf 169328549183524)) (node (lf 9003002018649834291348) (lf 134699570298892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 991345) (lf 891789697402585100) (lf 991345) (lf 991345))) (node (node (lf 103914386137229) (lf 1026937269984591883) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211759) (lf 9150539925943575281722) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 1103492971728814136) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 7305658333195195957270) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 111056043720736) (lf 10000343173)) (node (lf 3825606693) (lf 8412580074508629049372) (lf 3825606693) (lf 3825606693)) (node (lf 40136939708425) (lf 119853613269064) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 7969732104954111623176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 1053928084040663068) (lf 1071947978161766438) (lf 1433745)) (node (lf 3154468903) (lf 1026915279751938092) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 9150666042126304673878) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 954868679756480523) (lf 1044942872669356094) (lf 118209782145171)) (node (lf 135802102669479) (lf 9150503894947532996662) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 1103472078725873686) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 7969687075554907602964) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 981890277923422272) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826975) (lf 1103512763877933126) (lf 1826975) (lf 1826975)) (node (lf 3522869) (lf 828746997589868570) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3457387) (lf 765702100767555620) (lf 1368199)) (node (lf 32438613270563) (lf 7896161312436369653788) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333745161) (lf 954875278034370636) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 765686708812726280) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 8560118005998136262698) (lf 5435957261)) (node (lf 62126769446959) (lf 9150539918246993887276) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1117021358502264934) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7231817308207136849932) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 116553870278663) (lf 1044942872669454404) (lf 1269787)) (node (lf 8120705081) (lf 8855419040162426601526) (lf 8120705081) (lf 8120705081)) (node (lf 1549287205854937160) (lf 16442179616) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 131948912361483) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8412670166292385923136) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 6789032397843495747592) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 8781397861293667696666) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 1044919782925271066) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1053947873035337792) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 6789077433839769534472) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 42334217674757) (lf 3506553) (lf 7453376408669798318116) (lf 42334217674757)) (node (lf 26941055131661) (lf 9150638988642703196188) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 9150548947436481200212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 7305793433487435923464) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 1053942377691824182) (lf 891809488611885104) (lf 12013723795)) (node (lf 450611) (lf 7822257256844736544822) (lf 450611) (lf 450611)) (node (lf 1531272257522515988) (lf 1103512759717183496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521933496) (lf 6789167508031340363788) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539877081226) (lf 136348770959432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 963872580610621498) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350171) (lf 1103509463061299236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 6051225692985136201750) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 101159230963744) (lf 7158066364012550996100)) (node (lf 100067236438150) (lf 9150404801462079504412) (lf 100067236438150) (lf 100067236438150)) (node (lf 98530627489893313900199942) (lf 1026937269984591944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 882780298318970888) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 864776894657298443) (lf 828753595062485030) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 7822284272944942678060) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713499443340) (lf 981902373356781654) (lf 112713499443340) (lf 112713499443340)) (node (lf 7583965233) (lf 1071931485487497224) (lf 7583965233) (lf 7583965233))) (node (node (lf 954848892909928580) (lf 102263910350906) (lf 8560181064089500958776) (lf 954848892909928580)) (node (lf 169328549068820) (lf 918834384642572342) (lf 169328549068820) (lf 169328549068820)) (node (lf 52232775720983) (lf 1103466581033435156) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 972854491232206860) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 1080980466318344203) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732417495893935505438) (lf 9150548933142830039098) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832804045) (lf 1103509464403476536) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 828744798969462806) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 6272640672762163413028) (lf 11074117765)) (node (lf 7046897701) (lf 9150449837458353291292) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745223) (lf 125351171489864) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803301) (lf 6789149491433807593480) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695883) (lf 1116978478555529244) (lf 7969876236634862157862) (lf 1695883)) (node (lf 7449468967) (lf 1116987273641525292) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 12416376969) (lf 1026926274868150283) (lf 1044943972181000254) (lf 12416376969)) (node (lf 1107986675685277862) (lf 954863183406465078) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804653068439) (lf 1103489670912180246) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 828743699054985236) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1080983766665396314) (lf 14966579351) (lf 14966579351)) (node (lf 12953518256) (lf 1080969471201968192) (lf 12953518256) (lf 12953518256)) (node (lf 14967038111) (lf 134705073340496) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 909811792090497050) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 7453277329477995986980) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 8634031075386093895708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 8043744298613848326220) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411765419) (lf 7305703361494888349704) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 1080958476085461003) (lf 891806190077001770) (lf 3288604689)) (node (lf 62126769446957) (lf 8634040091381441675308) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 1103463281693196296) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 738667307118886924) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 117653516124167) (lf 909835981749305414) (lf 50031738740763)) (node (lf 136902151184567) (lf 9150611981338590085174) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 16442327072) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 7305676346494193844244) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 136347495743499) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 630578719991365640) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 7453277323980437848090) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1044925280483049504) (lf 1335429)) (node (lf 125355399856260) (lf 9150359765465805717532) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276964839618) (lf 9150639008433912496192) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 8559964864919107715080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 8560199067492894195748) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 7822239236948668891180) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 8560172030501967134728) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 1116992771199516683) (lf 1044931877553176624) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 8855274924974350483510) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 134699569905676) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007229) (lf 828739301411323916) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 1053954472319729740) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1053944574500208698) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1103509463195516966) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 1044917583901622294) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 108856349278240) (lf 2483101701)) (node (lf 2617548809) (lf 837755299443458076) (lf 2617548809) (lf 2617548809)) (node (lf 963883583311200390) (lf 1117009263874179144) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500755017) (lf 1044909887320227848) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 954848891969896476) (lf 828753596270444582) (lf 647185)) (node (lf 846773498580123788) (lf 864785693300752428) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 8634103164865969160278) (lf 1695823) (lf 1695823)) (node (lf 132507124957360) (lf 666609712812425228) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10256777044239291965446) (lf 1116994970222805003) (lf 1044936275599687736) (lf 10256777044239291965446)) (node (lf 34638307680295) (lf 1026920777310076982) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 1103483073708097556) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 6051225691885624573972) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 1026938369496236043) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 9150611983537613340730) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909938767) (lf 16442327102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506477) (lf 7305793441184017317910) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 7231871364596804927524) (lf 13221798021)) (node (lf 7046832137) (lf 981870486714122268) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874309) (lf 128649974825032) (lf 57729796874309) (lf 57729796874309)) (node (lf 16644907236) (lf 7453232278088559411208) (lf 16644907236) (lf 16644907236))) (node (node (lf 1433759) (lf 819749699509993516) (lf 7969885243834116915238) (lf 1433759)) (node (lf 16040468655) (lf 8855355984270085161004) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8855491117547673960538) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 6051207673089068548108) (lf 2023603) (lf 2023603))) (node (node (lf 14563844233) (lf 1053947873035026443) (lf 891820483728162884) (lf 14563844233)) (node (lf 1107986125593821334) (lf 8043744286519220420662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 1103512760656707606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 81369229426708) (lf 3293453) (lf 3293453))) (node (node (lf 1297071879269629980) (lf 1053967664244621323) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 5033730115) (lf 8043699256020504772672) (lf 5033730115) (lf 5033730115)) (node (lf 1818844) (lf 1103512766159634536) (lf 1818844) (lf 1818844)) (node (lf 3506491) (lf 6272631660065350516762) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106507) (lf 3482023) (lf 7231952429390097743908) (lf 106507)) (node (lf 129204361732267) (lf 8412679153700431380508) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 9150566957436944203852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857655943338) (lf 828737102388068360) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 7969822198936891752496) (lf 11879456909)) (node (lf 132503030849709) (lf 8634058105779951190060) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 76969974956044) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 125353386082376) (lf 999907975236288582) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8855491097756464660534) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 134706147213344) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 7305793440084505690132) (lf 3326231) (lf 3326231))) (node (node (lf 15235113123) (lf 1117021359509012586) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 8634040102376557953088) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 5534689829625983565832) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260743) (lf 7453313352777456877594) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 972862187813453850) (lf 286725)) (node (lf 6778298403) (lf 1117024658312331376) (lf 6778298403) (lf 6778298403)) (node (lf 55531042021381) (lf 8634058116775067467840) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603336999258325028) (lf 7231790284410349322248) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3506547) (lf 8781478931584518651940) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8855419025868775440412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 1117004865827815500) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929839) (lf 8560117987306438590472) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 972874282441359408) (lf 1812111379)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 134699301715976) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 6125057699778824273932) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 131948912115719) (lf 1044953867785797712) (lf 102815008776339)) (node (lf 1414164371814629402) (lf 7822284280641524072506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 134701180764196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7969885233938512265236) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3490133) (lf 1044926379994693664) (lf 1597575)) (node (lf 3691372583) (lf 7822239228152575868956) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276964839556) (lf 1026932871938015304) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798918) (lf 7453178234893030866952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 117656804573195) (lf 765703200279183398) (lf 112711552868493)) (node (lf 103915728511147) (lf 9150404810258172526636) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495239061920055308) (lf 1053958868151615572) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 8191246156226359771144) (lf 1974385) (lf 1974385))) (node (node (lf 5704491029) (lf 918836587893719098) (lf 7305793459875714990136) (lf 5704491029)) (node (lf 12550824083) (lf 7896071254737473241142) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1103489670241091596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2015470) (lf 8560117989505461846028) (lf 2015470) (lf 2015470))) (node (node (lf 1279039888305586188) (lf 963886877550231636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 8043735281518988918842) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810651) (lf 134702522941496) (lf 1810651) (lf 1810651)) (node (lf 3457321) (lf 738672807629848598) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 108857020432416) (lf 2483200005)) (node (lf 3825524745) (lf 7527136358968959959068) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453701) (lf 1080981565829988424) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 7305649318299359805448) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 1026906483658555403) (lf 891803990382592038) (lf 1187979)) (node (lf 3288719399) (lf 954857684640268332) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1117010363385954390) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 6789068428839538032652) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 105562444988480) (lf 891820483057057854) (lf 12282224791)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1103509461987557396) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1117010364392734806) (lf 4228112411) (lf 4228112411)) (node (lf 35737953509409) (lf 918839882200711232) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827035) (lf 1103509465208782916) (lf 1827035) (lf 1827035)) (node (lf 3424565) (lf 738675003700281370) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3359083) (lf 8560036937906308562980) (lf 581639)) (node (lf 10920940896786848186376) (lf 1116978477548503068) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333810761) (lf 1117024657037197384) (lf 57730333810761) (lf 57730333810761)) (node (lf 1630363545429098570) (lf 765686707604766728) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 918828891312324652) (lf 828755794085740586) (lf 1140957193)) (node (lf 1450033) (lf 954857685848326188) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 8855491123045232099428) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053))) (node (node (lf 118759605059732) (lf 1116998268757737483) (lf 8560199085085080240196) (lf 118759605059732)) (node (lf 4362543159) (lf 8412697182392592056374) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882133) (lf 134701180551200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 8560027921910960783380) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 1117018061242564708) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 9150503900445091135552) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 6124949611188743929864) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 6494001596149522546714) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 891797393983979546) (lf 155659)) (node (lf 827429) (lf 7527046286976412385308) (lf 827429) (lf 827429)) (node (lf 117111747289283) (lf 8634103152771341254720) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 6051207670890045292552) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42333143965709) (lf 3408249) (lf 882795692287361060) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 1080949679992913948) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 8412679184486756958292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 74772159905800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 882802289357127728) (lf 12013707411)) (node (lf 1080969475564880016) (lf 9150666019036560490540) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 46734814781461) (lf 134699301863432) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 8560027917512914272268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043492070650799079562) (lf 136347495497735) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103366643826858) (lf 9150449853951027707962) (lf 103366643826858) (lf 103366643826858)) (node (lf 1558297154224209946) (lf 134701180911652) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473693) (lf 972858889278717972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3424599) (lf 909823886718533664) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 819740900933943324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 1117004865827602504) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 792708304429383688) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 819740897712504843) (lf 7305703377987562766374) (lf 112711552966797)) (node (lf 103915460059277) (lf 9150422824656682041388) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 9150639019429028773972) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 972852292208951304) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295408787) (lf 981886979388424203) (lf 7453376419664914595896) (lf 14295408787)) (node (lf 169328549183508) (lf 8633941017687197483062) (lf 169328549183508) (lf 169328549183508)) (node (lf 1761367) (lf 1103503963892465676) (lf 1761367) (lf 1761367)) (node (lf 991297) (lf 7969885229540465754124) (lf 991297) (lf 991297))) (node (node (lf 846763051944411276) (lf 116557293076564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 34638576148527) (lf 8412679170193105797178) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 134702523088952) (lf 1810645) (lf 1810645)) (node (lf 3260715) (lf 747680006884605974) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 118753162035232) (lf 11074084997)) (node (lf 3288637449) (lf 864776897207730204) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852103) (lf 1053962166686400584) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121098345) (lf 8560027915313891016712) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695889) (lf 1080949679992307723) (lf 7305793449980110340134) (lf 1695889)) (node (lf 4228243499) (lf 94564845682732) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1026940568653824090) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 7453151215494289850380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 963875882702389312) (lf 909835981346619454) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 7896161326730020814902) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1103475377260806166) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 738671705165398036) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 119853613269003) (lf 6375858207) (lf 6375858207)) (node (lf 106115490054320) (lf 1026926274868215872) (lf 106115490054320) (lf 106115490054320)) (node (lf 14967070935) (lf 134703731048522) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 84666556350490) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3506539) (lf 6789194542823244169252) (lf 1630343)) (node (lf 58827831877675) (lf 8043735265026314502172) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135754527527676485877828) (lf 8634031101774372962380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13355938164155175485482) (lf 6789194527430081380360) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731785) (lf 94564845453323) (lf 7453367404769078444074) (lf 2214731785)) (node (lf 4362477613) (lf 8043744281021662281772) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 1117024657037197414) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 116557292929096) (lf 8560262135479863541828) (lf 32437673631771)) (node (lf 991289) (lf 9150566945342316298294) (lf 991289) (lf 991289)) (node (lf 1549304248486494280) (lf 134703328296992) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3195157) (lf 747678907372978196) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 131950724382822) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 954868680964603968) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7231754255613330292744) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 6789167515727921758234) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 765702099425329184) (lf 1106053)) (node (lf 94569074278532) (lf 774704904660156444) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289221) (lf 1080969471202213952) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867796758692) (lf 7231799291609604079624) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 42334217805837) (lf 3539321) (lf 891802891542118436) (lf 42334217805837)) (node (lf 24741897609229) (lf 9150666010240467468316) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 981901273845153876) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 882780299124572168) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 1080963973643681803) (lf 7969885249331675054128) (lf 14161207443)) (node (lf 483379) (lf 8043618185729653817398) (lf 483379) (lf 483379)) (node (lf 12544182333624451366932) (lf 1103463281961631756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 7453250294686092181516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 981896878281670732) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 981886979388538938) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733373595) (lf 1103478676869480486) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 693636810148102166) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3227993) (lf 891813885987192864) (lf 1089541)) (node (lf 819750800901554310) (lf 837755297430192156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 116555078336584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274597) (lf 891787497707929608) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980976582794) (lf 85770967253020) (lf 7231952430489609371686) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 7896071249239915102252) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960038027404) (lf 8855419057754612645974) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577312605488242360368) (lf 8560262102494514708488) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 1053944574500093963) (lf 8781541992974418231352) (lf 1237015)) (node (lf 1499191) (lf 954863182198407222) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 134700106776596) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 5682272796012252938260) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 1080980468130512980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732417495893667069982) (lf 8855419042361449857082) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832803997) (lf 1103512762938409016) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 7231952421693516349462) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 7046733833) (lf 918820090991411228) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964745) (lf 1053967664244621384) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880548) (lf 747672309095251976) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1302663) (lf 1116978477548142603) (lf 8560172046994641551398) (lf 1302663)) (node (lf 7449600047) (lf 7822338316140471222316) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1053962166686498906) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 8559955859918876213260) (lf 2007219) (lf 2007219))) (node (node (lf 14563860617) (lf 1026926277485690944) (lf 118753162035262) (lf 14563860617)) (node (lf 1107986675685277846) (lf 8634031089679745056822) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804116066455) (lf 1103490770423824406) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 81368021467156) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749213) (lf 1117012562409111563) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115490054320) (lf 1116998268757803072) (lf 106115490054320) (lf 106115490054320)) (node (lf 14967087321) (lf 134705744511056) (lf 14967087321) (lf 14967087321)) (node (lf 3391803) (lf 84667764310042) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907717) (lf 3309935) (lf 792723699739787300) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 8855392004271011168284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 963882477289128012) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 7453277314084833198088) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 1116987273641295879) (lf 8781541985277836836906) (lf 5436088337)) (node (lf 7583834161) (lf 8855401020266358947884) (lf 7583834161) (lf 7583834161)) (node (lf 6107586579) (lf 1103464381204840456) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 747674506507845644) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 117656804573256) (lf 8191264204709729747014) (lf 50031738707987)) (node (lf 16711622839) (lf 1053942375477198902) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 134704670638112) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 7969786154746709934100) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 136348770959462) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 8043744292016778559552) (lf 42336097181763) (lf 42336097181763)) (node (lf 1053967672365564066) (lf 8190984947447971807240) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3162439) (lf 828746997992718362) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 828753594659684384) (lf 1597573)) (node (lf 1026915284114751620) (lf 6863008536317934354460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 9150666030031676768320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 693629111553441800) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95117487743109) (lf 3383707) (lf 972867685371740196) (lf 95117487743109)) (node (lf 1351106279510458380) (lf 7896026213243641315372) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388872717) (lf 1026937270118940756) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 8781532959386884407304) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 891813885987242040) (lf 1220629)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 1103472078054785036) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 7231952416195958210572) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 1080976070084001868) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 1080966172667084858) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 1103483075184492586) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 6125057705276382412822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 118753161887776) (lf 4630585349)) (node (lf 7046750245) (lf 8633913981795782049820) (lf 7046750245) (lf 7046750245)) (node (lf 113263053914246) (lf 981902372551442504) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121032807) (lf 6125057697579801018376) (lf 8121032807) (lf 8121032807))) (node (node (lf 385055) (lf 954848888546885643) (lf 7969822193439333613606) (lf 385055)) (node (lf 846771849111306380) (lf 8633941012189639344172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 8855464093750886432854) (lf 5436465227) (lf 5436465227)) (node (lf 16175186096) (lf 6051198665889813790732) (lf 16175186096) (lf 16175186096))) (node (node (lf 84023517546408279781031942) (lf 1116994971498381370) (lf 1071957873766563896) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 100062403821622) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 134700107022356) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 6125012668180596998164) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 1026938372113596502) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 1116994970223165498) (lf 35738356228129) (lf 35738356228129)) (node (lf 12913148743045081579550) (lf 134705744511038) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 882787995705966614) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3408231) (lf 7305658340891777351716) (lf 1105927)) (node (lf 7046897673) (lf 1026906483658915868) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 131948912361544) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644964585) (lf 747672310303211528) (lf 16644964585) (lf 16644964585))) (node (node (lf 1695903) (lf 837764098019508268) (lf 8560181054193896308774) (lf 1695903)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 9150639022727563657306) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 14564139157) (lf 1053947875249963072) (lf 7969885260326791331908) (lf 14564139157)) (node (lf 1515577) (lf 8412679167994082541622) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 134700509429786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 972858889278324756) (lf 3326221) (lf 3326221))) (node (node (lf 10625612834976808796176) (lf 1080989262411497483) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 8412634137495366893632) (lf 5033746499) (lf 5033746499)) (node (lf 1818840) (lf 5460866824533992112136) (lf 1818840) (lf 1818840)) (node (lf 3522875) (lf 6493992588950267789338) (lf 3522875) (lf 3522875)))) (node (node (node (lf 221195) (lf 3359091) (lf 7305739405685070168100) (lf 221195)) (node (lf 129204227498147) (lf 963856089010061340) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 1026932872072429644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 7231952413996934955016) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 8560118009296671146032) (lf 11879456905)) (node (lf 132504104607919) (lf 8855419034664868462636) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 882782497342226444) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421711769747) (lf 9060532296) (lf 1044943972181082182) (lf 87421711769747)) (node (lf 34638576115739) (lf 9150639002936354357302) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777877) (lf 1103473179177041956) (lf 1777877) (lf 1777877)) (node (lf 3162395) (lf 7453367392674450538516) (lf 3162395) (lf 3162395))) (node (node (lf 8338730055520019054755) (lf 1117021358502264843) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 8855401031261475225664) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 5682263782215928414216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 828746999200677914) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p39877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c24640b9810a02e205ac0850169184e3748612891f022c24744938116124a11bc06d046d08ce0368232846301b4118423580da08d2147c089051d0a1e044828685130224144428b81120a2a8cfc089233d0a36044828c8e271b9c38945298dd614a20a7c06b029d02ce04280b28163021405840b7810a02da308c6e90c21185e37486168c2b1ba430a452d8dd614b2293c6eb0a4d14ae375852a8e2b1b9c38a47178dce1c5a8c9c0872325063e043818e831b021c0c64193810e064a220c06f0881110e0378442887b0fa421e51b7809e46da8c6c06d23194b4615b8720a59f01fc083819902f14b362f98034a5970a84964c7c90f7721f43dd41b1873e0ae20d7c1b10e3e06ba963c04b01f646d2962c3c103c14b0e30784208f031e0444d879703b511160378444a5830e6c1c952bf8d2e1caa3f4c84b0fd1202e3f5880aa4c31d543bfc8990efd1cd607a80830e6a498209cc10502714af60188424a3431cc40f047ab8f5609e23b3c089234103163b380c4a57705541ae5261897e498293fc06524fd4ae6012801d00f1494e929809ca56f0f040ec52b581c603f40dc52998fee1d2a3a0c06101061d0494e52798c4e1fee440885e8ecb49e40f04761818a1d9444587fb0ec222643a5845325324a7a403c89b100d4ace04482d901c512460458490a5630c1407152ad80c24ab243dc0c510f604ea957c0c50ec21d9444c888b0e961fec956c075001210d2955c5790bc112560458494a55301b416d80e2a54f117c27052a587822912951c0cf061d4a8601c809ca53b12fc03083df25394a7e030929d88a610da94dc81309c54a6600480748ed71dac062529780c204ea94ac74f102d4a4e3b080c49103227444086cea52307bc16047e790ea1f9a91bc0c5246e078293fc109038a02041c0833f02f249fc947c7770f0548ee00a80c524761cda3d8c84b0f611fce44587f2a51b08740f782bc90031fac400528b8d720c3a944d22124d5494e92980c4a50f07bc10b47638ec6031291ec381018a48f40bc51af818a139c8d78760a50b03f4184528380c2039c04c807525031d3c3ac527f821204e213ac38104e949f604082748f8b22743e247d7913a1f5a93dc06101de06fc0ec813924f31ddc3cc5277903a1fac3af52758f62212c3ae527381fa0acc1845259810a03f41599258a4e31f243d3c87d0f4d1d163a28826a4bb0c5c104925c9077227441d47698ed20312410c89d104149be18b832ea4db0c5c1c3526b862e0cb2928c0fb24a149a60b99267862e49723d5c0c524761eaa3d4c8990f5149960f58625045d1e7e445879ea4c71e643a7c88b0e9d498607c80c4a4bf0c5c0ba925d865a48541c347d5913e1f523e2c7c506591d5e44d8756a4b7180c8e5c6cf2396214292cc0550161495e44d87aaa4ab031404d92538ec222643aa5251810a012c0584741900203143a0876aa49f1d94062524d91161fea925c0630e79492602791b4a48f042439e524580c604e2921c87b01891cf639e80c48eef222c3bb487b8eee222c3b2473d8e7a1d9a3b9c8990ee51e16062887b0e951de643a87848e7b1cf43bc8138a483071409c523f91361e023fbc8990fed48f63c0923b91361d8a91cc0c5246f21ec3ca4191810e064291ac0cb061148ce06287358ec21cd4918c79503b548be3cb876f91361dba8e5c89f10fd21a604591ca844322744344219843200741104195810e044c0ca487b91321d823a1c74310f548b62dd85dca457007c01982168fa7021c0ca47478e8e1f4a90ad2150fa948a60fb81f90dc91d163a28894a44f029425d522582e60682911c32f2443223c90fc89d0f89487637a84310a81486e37f86e706ea1c5a90cd1cd00691f3e44f87cea42f1bac27c85750b6e04c42945215913e1f0a909c4ef0a29220e44186ce9047224441148399072227c3c452118df61c9a907c5cb23ed1d263a488390b1548362c185e0a41716341c392099082213c3ee5207903e481644f8838a40705cc1c452018b6606d28ffc58d0d9e20f44488882a3fb150440f882b913e20aa8fdc39107260c9414445f78bee1b928fcc78d0f8f22443e351f7860e0bfc07151f589e216322fbc02f006217da8f9c1fd05c20a228f8c3a10e4147be16f8288a3db16d420a84b0a3d716ac24584b0a3d315948f3c4ed0a25479600d8031083d478e0f881ef072947860f782ab050d477e2a9854d023915861f48560a3bb022c26983e90929476e8ed8eaf08a23a928edd1d51d66115475151d987360e523f0c8990fc1475e1cf8720a3ab119c2278ea8887f01bc21f51d38ffa474643a8778a39f035406d8034a39b07c40f986e4887b01bc269843ca397135424a51c9961e0e6c5e251c78d761b0416e84dd01c54716088850aa38716c425b51c18db21b7c2ae51bf897e1392422c899108946f62d884baa3772b0c1cd8b8e8e331b9c38c51b98dce1bec38b51b780d203fc03c51b580d201e28d9c4e123631fdc8d7c899102546b637d86568ac3022c269848c8ab7158436d855aa35701bc1f0843ea35316e48d3c3a30e4146961d091a38b721c828d0c2e10515467e0fa8286a33b11dc335519b911e214e44e8852a33316c439051978dc61b6c0e88356a32b11dc2c851938236063a8c8c4fd09fe00d28c7c31d074e0e128c6c1f505be08da8c5c4f10b154626115836704c1) (ReplayFast.packedGroup 6 0x126c04d47b38fd61eca93ac1eb013249d493e53cf8aee4f3a0bcc1c5021205e296ec04925b91a463328690a7a304140848ebaa79f17242ae53cd8e6e1d3243dc06310f54f2e02e803485270b140f4829304ed4f26267861b086d4f1e07080cf25734ae411853c583a2044c0a753c38a8a4f0626c8442a74f134c9d35243837e490c09e431181fa02d2185c311019a0c2a9dfc31f071d4ef62dc80af03714eee2d785e0a773179430153b790ba214292dc5e524b54ed62d78720a76716bc29353b18dfe195438a53af8a0216829d6c10d03194eae27d8526a3c30b848f053a986f21c5a9d3c3e9087d4e96300842790aa21aa20ec41d003e109a9d1c05709564e861f1841ea73f1f34196539d901e12929cdc5a909f614a29ccc82110a618043648512a72f13ec295537b89f214a29b9c8670f694ac620a861493db485493749e98e0a052c1ab49b190461f624cdc5ed0cf126062d5848b0b3d25662d681850b4124ce2f8803491df20f44118514915317c42f7803485eb22a44f689b1107e203c041807d05ea26044cd42f5915227b44d888430fbe20fc3dd85b100fe01f404089e90e4224cc477829f05ea4dec4ac493380fe02041cd893293d31b9c9b948a993d222a24fac2fd256122a69cb85cb0b9a22a403d86bf23ee256439386fb13e94e5e39589e9936220fc43689e8a72b0e6c39053938d3e038a4fac72f13e94e462bf85d8a71304c429449cf85ea0a7a4d8d3891362270c4e749818946137c4c0538f824e06929c6c7bf0541270e2e385dc93634e2403f808326de163c2c889b10b7613c44e1938b8ae217629c4c07f0106169c2d789cf26de26c29c3c30307a54e16140867aa707057c0d9538185020e3a9bfc80f107d4df618186bea6f70e64499c93326f30c5c1c4537783de0a229bac08301024dc29b9c72d13e927a6041808113d14dc62f3866c93d31a0c335869713d14dbe2778590a6db0ca49b5c01b042d4da638f84b0a6cf16ac2d2536587c211123fdc7fb0c514d8e0ec92ff01314d8602b80b2a6bf0e041dc535d892212541f191bca6b7016410e53598082018c074935502724d5e3b98754a6ab067c04c53538dd208729a8c5b303714d3e01f844d086e4a6694c8074a223444488b846322154446226845722214d362d385b1031e006c059534b809602ca9a4c0870b96171c0718023031d4d1e0e8811303194d162cd9192a6871aac30d868ea68303fc99fc05123694cf60e5833f24894cee1f0855325dd4b360768045093e02728c2c5f5259945d68c284c3099a45d28c2d185098245da99cc5b70e414cde15a8720a66b0fb41f586e4a47b0204167923c8f57020416783810f554cce2d884b0a6634b7c1c2532f87ca107a996c873107a162a995c69d0e494ca6277858aa64f4b2414e5325898210fc89753238986213a990c3cd0e414c7e38085c90e514c7601c845f093e01d498dd28101354c663a9881d09cd4c5e3508724a4631dcc9185315803246d2989c5ed0c214c4634b867ca61f01348da530d85ba0c22985c2dd0d720c32984c2d1249d4c1e1d182bea60b0f6c21a46998d32038a981c05d083d4c060ed809b25ff1d5c3cb52fd87ca108a979c4d925e54bee2f6867ea5f31dc43ac52f78336076a97ad29509c14bce2a98442a5e30f842a292ef89b21112976c31707094bae353865aa5d3127c04d473ba3a21cea1f3c3e70ea14b9e19b837aa5cb0f8420f52e38dce1c8209fc53d027d4a6e427929aa5c3463c96fc7df0d9d4b76288812aa5b713648d552d98ac61782947c13b251e05ea96bc5b50e414b5626d91aaa5a71cfc3e152a789824112950c3db086d07ce10b81f30cfd4a7e40984e0a52f213c40984e4a527183c211528390622212932c79b03c1494e1f08422a3b702643ad83e78f36076a1f2c3e707ca1b928eac7010b921c9244fc7cf0f85227627783fd0a251f8e92b87e286b70f040e081e086a70d4c36e835a913701f49294741898e1d0213ac08104e9226607992a69123130c273488b80ce4992444c07d2505221e31791da827306fc09c407980de01e2441c1bf252d21f6260929e90f301f4950487780b2085a43ac46923a901d6030807482f301fc0bc409d80fa027213bc08104ed05ee03f817a82fb01fc0be443780ce10da04cc07d013111ee041847a886b019c21a443b80ce10ea21cc067087108be032822e827f018c09f413b80c604ea09ec063027911e6041847888fb020c23e409b80fa026a13cc08104f111fe041847e90e72244441486191222182417c891105d1e9644887a490ab224442a47b7913a1eda3c5c89d0f151ce64458738906f222c41b477191161dc2427c89925251cce44c8732900b226443947ed913220123efc7ed0fbd1f363f687cc8f7f1fb43df47938fda1e4a420c84f108120c64278830904f213c4134811909e20423c8c84f0f2121b643e886c90c721f4431480f90fa203a42bc87d10ad1cfe44f873e90cf227c433485d913e21723f5c7eb10f121363f5884c903b1fac40e47f58fd61fd2425c84b10ed212643a88488f3721d43cd473791361cda3f8c89b0fe11b3e44486ce910b221c367487f910a1b3a39fc87f0d9d005639f80148e771cec00a47398e72005239bc73700291cce3998014a48304240319240a59f06f496751f3811247ca8f7c08923dd478604491e0891b)) (q (ReplayFast.packedGroup 6 0x25c468c17311a127867a28f9513c23d5c1378e0c9f2b0224043899706d226741378fee93c3034c042802b010e025c468c23713c12336045808925f60214016801920b5231648888bb8e5a23447a9943d117623147ca8f4511993e56045808904de3f9a4dbc911036e506c04580890b4e16c44db826f1f2a231445d8fe788ee0da48754f9584de3c5604480871c1a265c1b48fee9c1b0214044809706d23c524dbc1b7283616c42d389b693c33ba476d833b1dc926de0458085005a006404480870e5a383446889f9136e27544cf92fb02e6025c21289e108063bb2706ce0d1eab3d147ab4e0d92223d144ce83691c193d0e2018efd910a239e413851291bb209c44248ad8b7212da0dbc8dd122206dc1b4941b115a24ec47348eb9eaa3d0c0cd8ec691cf239c70681731dba23aa706c08b010a00b400c80871dd23ff424e841f1ff124ee2d88f52836f244406980850056021ca1688eb046e16bc0db88dd06d2021c0b98fe9045623c20dbc8ad074204c40db4911a82e0de492e89111c1a24ea77cd4210f95383677e88dd063a0d7c06980190056021c11b9017283622b410b8ef9023e056ca1d832f285a1f0c47587d502e60e1c7ca8e0d1fce093c710506d8dd61c8282dc4230971405e77e80d3079a00ac11b88dd283622b480b8ef89e6f1a0c3934efd8e5a034c015823713a20e7c48c8efd1e6e416c37487210b66234282dc197202f50749da943a9e6f274477e839f010a0224015935b057d3bf60428087035e234477ccef91dfa0e0479b4f61810a022415e4f398c06391642b87c8927724441bc925d11be24ec4e8c39f010a022418182bc92570c541974911a82e034c015891111fe08dca0d88b313a250ec722892a9dbb169ca1e4e458522006401582171dfa08240938f39067e3d824e8c291010a006401586eb0b5e1c841e68217041227447228f53124e025c76e833f1e0d3f8e2d7857126f53f763498fa190961da2785c2111dc53bae7a7819b1d7d34d6239847524752446a0b941b122200ac1488019042e082404380891fba034c01582371e15274604480871a6a3f72488c9d1282e0de492e941b01a600ac11b8291018e022c0428019011209bc80b8fa125f619f410d930b12220e047758f298c7e19244ed4eeb9e520a5c8454911852200ac00c821b01a608dc04280871dd62444324820b1fc93bae77582971f2a3f8a775cedb1dca0cfc7754fa1922a23347d08f370b5e50ea79bc085010e3cdc77e501793a23f7e38f83d29f43169c7ab4f0b9f4234d44584997917605cc4cb4e459e160a5483849d1a82e506c069802b046e0a44063801913a20f3410b8fdf116246d47224fdf8522006401589d1042e0f34a0b941b202e416c77c8efd07023f7a82dc291003200ac10b83cd01a608dca1d815b285a3914486501785220064015821702e63f7e1048fde9ea7022c04284b693a3506c4e84f418bce180a77cc0891e823be40cd819d1ea53be67a0808501123b0c0cc8ef89a6b02140448f090336405a4e8c08b0032022401580870e421b54369941d26a6169433f906d1a6a416c4e8506d803200ac9a98089119a416e104826f1b0134d6042808702e6346c69a819f1abd3d5e7ab88cca0ab11dc3334e45811208247ef8fa10702416c722824320e13e868368fa1067e4152a21c6450c0551062f3826f0cd150fe23b858aa85b022c04385a928594976a0b893f24ba506c46c817313b2169c49f941724ba506c46c817313b250f604580870b8e168aa1dc029003204d2a1cc5e704de50de23b866ca86b1454a19c32f285f1f344144fdf810a02240438ee31fba0a547ef542d89f6169292ed42f285a0d7c92e542fa85a247c069802b010e50bc11b82091f2950be14880190056085aa16c91f063a0d7c0458019011200ac47e839f1fb6080410e832d25f61f0c500942d240a169c98f85b113b2272c4d284f123293f6e0428089057d3e567ed833f1f29383619f8e0d047a3e5279bd42f067e3cdc7c9819f1db550c62dd8728a85f02140438fc91e7e067c772542d873e021400c80890056475ca15d353057d50a613783890cd2509e43687daa84b215c3004fcb84164ee27a0c0850112021c7738fcb033e3d02a08c0d3018e0c327abc17313a13d16045808926213c7678e8ff69dfb02140438f4528223d5c0ce8efca8471f5c3e84f459e8a3f3aa10c8270a29507e2e485daa83b00a400c86eb02694a0601c8075250221e2a0dc3a1240150661d083d0a40302140439200a82f00a4068814f0af2505a778c19f03323bc2a0bc0d10052053ca0ac5c90bbd504e34b86be92771cb449d4f459e8a067c77554118332066c764540f8e5e248aa06c19d1e0940d637e857b0e2d3c7678e819b2069502e3808728a8130b7ca03c1f50461501616d93faa807015c05a54018d861b242a053ff829613e4293855d25b6157a0fec1fb03fa1b929fec081058a1da29fdc1ed04614fe63128438a7ef042443d53f5891e12542d593aea7e7020c264884ea7e303f415480b4a7df136c22153ed85b20a949f5c1ef050d4fa61c18880a7cb4f9473d824721654f9e79380411ef54f9612d824104b2398a9ebc06b27ad4f8e2f38606a7c3126c24c8ecaa7bf1cbc9eec73119e14f6e3988ce0a7b31cb46045299a53210d29ebc06f0ab54f5626d8724a79f1bf49e753d38072) (q (ReplayFast.packedGroup 6 0x38c445282d31cf9229622380691cfe009c00b841f092e22940368e551d0e4a4c72180f700d638540df84c101b2032402f884f0f2a204c0f084e507761a9c11c830f1cdd3db628b8e0300d252b27b2cead093a37d27b1c06908a252b2700ce031c02145a701c5171ec6117c1fa806f1c053d8e28b806f00da057c2bf8f631eca44c485e8459227a4a4c11e90809ecb01bc036845308d644d485c929328cd3d8ea47912a9c0b410422990429c07057ca534e0180de01a40af8e809bfb0cfc8a849c1938211a42359182938345ec236917e8a2f145c03780691c123e142358f8908d23e1ca46806d1eda15fc949823d1ec5145e28b845308b23e4428b844d08ae114c0368f6f1f023e3c2bf9293047a3d92453c57f083d145e28b806b00d215e40b2451780d23804034806b02ca382c2bf80f7088e114426085830ac637f445384310a2d229e034806d1c0601ac6fe805f114e5274702451793e626bc4e085390a7e145c3a2870ca96b1ff492691d1249e003c09d54b388963a5aa58c84b0d2552be36f86d90abd39ee73d8e62a95b057c74254aba13e08f487054a9a43e0cd2a53d131294b11348955293804e005c9494fd380fa00e404d87590eaa1ddc4278227248937b60cf8dec9ddf3bbc7e9819d1e013bbe0cf81991ddd528e25581aea9431b343638540a93f122c33c549d867e0b4c921549b815e12ea9fbc3df08f14be60e293f69d07083c9354dff9bc238046ef819b1bfd37866f08de3033a387a6f0c19f033237826f6c09b25f204aa452c06900fa020c4528ded09563a0aa4cd48f1d013876037806b00d238742288e189c7b01bc0348e3d08a238daa4bc6fb0e29525624b8424a92717943005491873e0c0c1eb48b792de049c45b548f88a6117c893548d80de5234229845f1ef9523603780691c0f38242238e06a917207427054898dfe0dd438a548786f246e2a42c6ff06ee1c5a9a7c3db269d520e037806d00d2396ca40d05f049e42ba831c06d00d2397c831824f216151fe969832ca8fb23149dc547b862a083c2f293b928f31bdc8e54e7b847239ea9dec3a3277951de2db85b9083d51d6037806d08b2092c86d5473854a0c22a38c39907a551be2d68720a8db50bc937546b8606085aa34c243047a41baa33c06f00d25196740823d20fd518e2188401224d4a0e37a928324390d4e036806b06a550ae38e942aa55b1d443fe8453255907fe36f86e303fd518618f945787360e42930c0ed039206742c392e924c2515aa2fc3db089210d2404c7f31011473e8e7843ea8bb136c21f545b895651661f1848ca8af041c0ce817aa8ab1c0c3935453822213ec09a459b8b361f4aa28c39d2345513e2c3817c8773073c16b83b8a89b0fc4372544b8192031c1f1805b006908be166822ea51f07140848199251d3e867d0868ea893106c02c8614a88f50ec3725445874650f60da9351021a1f4aa1dc4d70ce20fc4247542d8ae2507a2d1c16d08e2168aa10c86d107d50769ae91c2a82f219c3e153a58dde1bc4396931f19894e861cc93bea73f029c25b535b88e2199a2fdc7c30f9a1cfc44b85fb0e194d4e035806902c94af603682310056038a92ec31d02e647fa8f0c8410b1943ae1cc8720a0fb13e4838c7050dc9416e27e8420a02f1bfc32d87129ffb1b2c1984ff988023fbe2f386009fcf1b1436394349fc316cc2ee4fa58e061ca27cac3ff0c8e18027abc20f06621f243e58857104e180c36485149eab17b497d91e10cf13d4e24584b89e2b204442c4edd8c26184402e93a09c1b179c9d2866693f3179c42888670ccd27be34285e90ccd278600d92bc93ab082c17782a2923315fc9cd491180ae02e247fc911036e23fc37389d1073e0354069808b0112246497d86a50e421bec39285d70e2d246648881b711fe246437d88fe9233274448c49278df6246632d871491ff034c0158237036e274448880d50116022447f865925f61a94493891913de281c4fc8369045626de85290bb0cca4312493c0d3005608dc39689f7123e2804115868506c6431247fc8ff01a600ac11b81b713a22444493891913de263450349278e5a249a4c6c3690456430a493c8ff01a600ac11b891113ee247c1158363218523fe0db89d111bf237c4f786411319237e328863b130523462f38603118b4e7c42d48b38b021c5a0dbc1b7118a24fc47f836911a2244446f8085283624ec4598927012e3c9c3298924920f43b4793829521fd234648881b7118a24fc47f80d3005608dc1b488d1045624d2468c8df0116021400c80890056429478890bb052e416410d860f096a42f485b8499124d06de48888b12836241c0db891111fa236449d941701a602140158087134a025c76e88d113b1267e83e8fa5067641724cec20b0c11265e1ef923a921b00ac11b4907836e247c462c911116122ee2be91b891631bec0f9c5830e2d06de0db941b03e622c445d8edd121922ee0b980850112021c39689191e8a24541378ee7012e24ec48341f3922206dc462941b03e616bc45d41f3a85a16bca0d89970e5a0214043899f03e63d4c4ce80971eaa0dbc774499d9e8a26720f9c08b010a0064044808713aa27e40b9836503e63ba414b8fe0933f3d4c78a49978112021c1378e0d06ca3fbc7a98996918b06dca0d89b7118a2444a0b943d1ea61cb406980850056021c4f0899f13aa) (ReplayFast.packedGroup 6 0x40b41d983f70192005c059806f1ae216cc99b43f780de35c499b84af07ed0ece037806d204600ec78080e707661d743ac8099052253ac11e90188ef7143420f475d876601bc0358f9b020a01b4811803b0ee208f4095824b20321434824929307ef410422f9046876701bc780806b1f36041403690230076036406b80c90046065c777818d06fa40f40e582d3067e4cf43bd823d0fd240641d983bb06120a44152902b00da01bc81181eb059a039c03e805f004e005c93e87ad0f621ce43ae823d10f2092c80c849707ee412496190408edb3db40bc806d00de090c81141799eda01bc036806b1ac605e43b681bf1e5e3eb23b6cf6d00de01b48048f6d0a2e03bc01d806f00da01ac22f846b03b61e643b894830f02090c7d690cf0eda437a3c0c06f00d6442c88c8fb30edb4a4c082850d025505e67e988311eda05e422f846b1142145c45e81051ac600ec08f80d900de1e041dd8dbb0a1a16dc09581b90eda49cc3b9933d047a42226ddc5171eda358c0bc845f08d63f4c41888a1117a04143c083bb00de047c06c80c9004e005c18493bd083e37046cdc5b30e412286037806d004e005c6cd88a1219d22f6037806b004e005c6ab8fbd114351dc390478181de00ec03781bf24f6076419f8799047a451c8aa8771211204ac286929282f320c46b18fd31eda145c037806d00d6436c7e181050f0205e41dd8dfd24f505e60378179201e01bc06c80c9061e2284a3a917e914301b403790db1b92035c01186b90e4246042d682d50fa60df4796417980d601bc0bc8fc29063358c7e98f6d0a2e047c037806b00d2059441888a11f86403c3c0817982f20df4035806f1f8601b486d823d212e4fb487a927f22a11e060df80ef0f0122862b18f6d08be11ac2bf85790b0622f446088d509da1bc43a2870c906322847b6851701de035c02f8023031e49d422f8f2b1b7620c40e184c324653cae037806d1e5536ee06b8023031e0b4c0378dbb22b6451a93ac02301ae06341be806f00da436c79682d322a13cb6037806d21b603bc01d8017004a08f484b821705220acc1528f2d24ea43d26b1cf6d0a2e01bc0368197033e358c86d8f2d29da496411e9096a9db01bc0369009a1b63fce12191149e5f090c7d94f2ba19e01bc03690091b361c826b1c51701ae065c0118f6d08be358c0c78469033e3f4c0378ff31e5634a4797915b8e42402601380170b561486290841e9fe73f4c7b68ff30192005c05980d70046063c2d5806f095637043904ff38192005c05980d70046063c2d584b11c061c826b1c199032e01bc064806d002e358c7778feb1ff6402405984af266e090c7f94fd39eda145c03780c9002e1c7438f85dd0bc23f4ca768197033253c422f915b1dde02c415b8ffb266e520aa78c06f1e5a3d8c80754ed9eda1c7c2f085dd0b7620c41d083a301b20324a76515b80de009c00b94c51ec6167479591c3114d3f4e38f85dd0b7617847b68517023e035c0138023002e02340cf8831073a06bc3e9859d238653c422f88a7033e03bc037806d00d6017c8678fbd22b604140df849b097e3f4a418c5631eda15fc2bc8583117a230446a84ed0de21504416883110422254386846523d152fe28b811f297d53c6036806f21b6036406483a30742090c1849114a9db0c24a7594829ec7035c0648023002e06ac7b180b0a5cf4b9c9ac50f785aa0b3487b54a781b20324a765483a94e01bca4194ef847a41caa76c2b5061153ae00b8025042d53a606c80c926420c22a70c19f29c1539e0648017055a02c2a72c08103d61cdaa71c04129c303a404d52618b6e4dea7b6c06900de3a8c7b68ea508b63a547c285e08f0704ac3b887829f0b009c00b85af1f093db6034806f1d46145c06d80d70192009c01180170afe3db42eb85a70b6216cc753818f083e12340598e251d2a3a846f8804924c13db628b806900de38dc75180f71eda342c3904f6d80d201bc0358e19037e04140368e5b1eda076c3cc8777267a3a327b6c06f00d2067c6f880d7019201bc0348023002e065c0cc8f6d01614c060cf93009bdb01040748deca9bf1844a6ec6df0a5538d603780691c6a38e42238e36a9b701bc03494db1d2a3a8c22e8ea8a9b752cc74e84471d6553662238e5ea9af37d42238deea9ab39cc2238e78a9a701ac0348e1729a3111c70d54b388a252caa67c71f0bb9533614c809ca99716fc426877ca99301b40348e5f01ee38b299bc0d901924c8499b8308a98f09bc8c754c581ae008c3e994c3873a063aa60c8290f9a0cd2a5fc06b00d2058aa5ec77d109a170aa5dd3a50e191d163a28512a97316ec2ef54b788aa118474a548da91a457c2369162a91b118c2329182a8cf113422c845722dd37066e4845f1b813e462dd85da914b115c2298459230d145e28b88a5291a519c229844d08ae52dc7c89168a96f22942f054ad9c8a1822a33c517114a523403794ad08c611a4a33915ca95b01bc8bd845f28ce457a9ffc70527fd529e173824329055236452851700de01a4a468ea51d46116ca338e94a91b01a4a468eaf088e519c74c548d80d2113c2248e9728cf17847c8c027002e14947c2c5b1083d3db67128f638736063273ecea908923a72718c6fb0e2538560df81e09c07009c00b86eb0dd2108a700c0d901920c3a452c5171c0638047b1806d00d23db40af857f1caa)))) (q (q (ReplayFast.packedGroup 6 0x37f61a382329bf707b41194df9891a4bea6fbc5ed0c2537d626b82e10cea1a92117c1eb045d37ae2e793ae9bd3016409a4de5a276451433290ec9bc7100c9f148a1914250347ec4de18b5e14a26ddc6430c72193467249f388a60eca452c64f0c763182443c8a5110d21d64528eb310ea3ada4e0cc35024e297a452c8a51381269e6558403190d166e08d859a919311a427348c181f64d2a453c2a50c1e226e0f7821a906313ec2d0476d83a64eb239ec0ed098a226a35ac3dd093211e20fac1f523dd1486a40824329dd145e9189240887717cc2448678885f08241078a1486a316cc8d3434f811601ac1a8834f24521b941f88034885707b411b43f785020ae2116c6d90da61b7c914822785b608c20bcc2c901f21acc8d740db80ae02c2013c027106103662dc81b881af067c1fb402780d6009c03480d91c3652fc0bc80d70a2e38747c28e0300d601a42bf85792526383c06d8e132642230206dc06900d601b411c8e1081b305e401380d700d601b422984591f8a3ebc2bf9293047a3e9a06bc06b29a611342298fbe8193111c75840c389de144a02fc7110cc1009e21d8f851062032421d805f011a15fc0138017096e107a02fc1790a2e52fc41880db08760324701806d00d2030ca648e5d1bce020c290805f266e394a02fc06900da38b402f82c91cad017e0df810500da01a402f88c903c20f0472b40c38a2e05e4a5f883101b610ec06480c31c0601a401380170afe3e1420f84b701ae38f494993371c5608e471740d78876009c00b88310afe107c24b851702f252fc06d80c901863e1425b8e0300d2035c06c8227010601fc7138f630e41089e07b81bf0982017c35a929681b3145c0bc94bf1062036c21d80c9018603dc0df84c11c06041402f80d9010623248d0929681b301a499b8e7681af05e428b8105106252fc06d843b0192030c26085790b06009c00b857f083e125c06b805f01b21df4113813881b305e421880f7092e130440e84e50e5a27ca06bc0f7037e271c09d877d103a1cb427240c380da01a402f8027002e035c72f8e390186125c45340c3808201f408281bf01d2030ca7040d780d238e46fa80d71cf21484701933681af06fc0348ead098e020c0368e5f020a017c07a82c70e7a0cfc74740c9887620c40138017114e10ec70180db297e145c082817900da01a402f8497095212ac3b693211b7637840648e5f1c7206fc0cf80e929c6030e3ac87570eee10bc09d80c3085608b2064c517008210ec70180db106252fc07680c91c7a06fc98040c980824c8406c80d7019201a401187110e420c2414883a3073602741bd818d0eb20cdc3bb9359134d378606d817900da01a402f8df51bc6379c260845101ee06fc6fc8e010d4e1ae494b82d51bf536ee99080d9019201a4040807d1bd21c8415383088edb10ec255883101b605e403680690eda01f46fa8de71bd611446fc857f252608e46f2476d887612ac254849701b605e428b811f01ae01a40118dbb1c7238bc6f184c11c7a03e43b681cd038a38ec70f859d298a06e40c7476d808201a40368e2d058e017c44d82990eda38aa6ddc43b0956125c06d8517020a05e406b806d00d2017c01181bf1b7637d46f38deb098203dc16388a3119214f40ed8df7032e37846f7c59d031d36ee0df85171ac701040749300934f490470f48a3837e03d443d4737842e185221dc0db02f201a4451843b00fa01fca6b8f631c52111c711443b914605e406d89a700d210eca6a82c71c6a03d40df8517020a017c2178dbb1d2e1cdc1ed804929c91cde034805f1d2e39b41ed80490e6e079c72582ab29d5228e0bc80db134e01a421d94d5058e38d407a81bf0a2e041402f8dbb1d2e0f6c0248d631146232421781d929ca1cdc0cb819f1cda079ca6b94e71c95228e1e988a2885f1dd421787629b7705e406d89a700d210eca6a8e350a2e04142238dbb07823a2a6ddc0f5037e01a40f087990eee4cf47454d71a4fa1ec49fe4d63878201a474748c98f321e543bb884f085f10bc09d443b81b620c4a5f81790a2e38d4a6d8711119210ec32f49af833e03a49b148c980d21c7438f83cd294e53a446494d6887705e403480db29b61ae44d784cf134e18943538e35037e005c21d8e971a1203dc3908d63010201f47348def0b624fc26b1c2d500be3f7221dc17900d2036c28b94db0d7226bc26789a70c4a041422383db1a1e1c846b1853d0f5a474c21d4d6382f2111c06d883100d2175c75849af9d6a111c74f49a780da01a4a6c8e5881b705e428b883101b652fa464c29125cd1d16277874481b7114c22680db01ae009c01188c90b4e16c47c285b30bae063c246904322d6402c8b2853d0b0e4a3a464c5790afe11342298d7108b2358c6fe8dbb11830364064872106120e8c4d38127118210c446449a7934e10c44d74dbb80da36ea6fecd7100da4c846ddd11d221e42c4949823d20ed35c67018dc29ac715fc22c8453089a0b9c036824321c6418c94990d2917b142c37248a1833e066477948798a7a52f43d648318a2e047c9a947e9892e107a116c04100fa04140df94e101d21d643aa87770e72213c11692448a43009c00b84af0a411eb60e6853d02751e069cd841e8edb005c012875d8c1e08721fbc29901310ece1d9845f08ca45fa1d9d15d08d6458a0bccf6d0a2e01bc0bc90370eda) (q (ReplayFast.packedGroup 6 0x1cbca958bf0910f52cc4cf8e230922135c9be8bf10e5e221c6574e23aa56388ca5994d29c4747cc71194b3110e124282ec22b20b9540e373831f0dfe1b92711d52b1c454766248849309ae4df439b4f7989e22b82711c99f2966388c5fa9529133e3e94a598f7923e654827bcc4911e87135c3954e23a96654a47d2899f296611c471191f32a2e1cbc6528aed042216c4a8f95029c473e94238849126561b7437687010e5e32746528b5b192a179c18a836109e22214367887310821f344358591065a4dc40b6821104d247645764c15863e0e5a4cfd4b32a5654a4a9995251c4654ac7d294b30922124c07080df265600cc01886dd0da21bb4380899f051254dc2ec85631e861cbc8cf8abf181e30546038b2f04221794277831528fd3d0e6658ced16fe33a464484ed0bca0c547a1499f8922037c2498031029e0384019823707c6007c9ca837b043a16cc09a8f79181e2cbc5f1820f133d3de6397836b19d2322454a8403024e3de2711d52b296654cc71195298dd254a41cd91f3272a124424985b301be4cac01886dd031e0e42a99d4b32a56221c24891f329a554aea59952b0e5647cca994e23aa4a388aa9cd5391fdd54f6276953b88023fe4a9cc8e710b1388ea5984910926038406f932b006600c436e8e2305121774a9bc71f0b66063c1ca553589de538e2768cb89c4752cc24884d71f4a03842498033046e4cac36886dd003e00c406f8471272a1aec2d9862f031e04d41bd91d904d2538c3978e23181a2cac52693ff2a69538ea718e238bce388c9b854e399ca2dd454694e32a6b049c1158f68aa67135c248552b87321cac71784d70d3e54ac24a52278b72489aa98c4032661267e201899eaa5f0d8c196552d88064e62a95c0330511534ea699525092154a639b94d30929549e06780e1061154962d885dcaa4716c42ec55218e5e2ad45f68bef164a0844319831506ca51f2a8fce4529f154761349370a86750cc28d551b824e52fc9f155198db61ca2a8bc72f16b53be62b284ed1df154562b18e30aa27179437b9511862a4b4c93f550f862a1bdc39f550d845610c4857550b8852189a499c6170c261064499496f804e25baa84c3150659541e7228334aa0b15ec37e8712a9b70e740c294daaa07179c9f1860307ea18bc25d86bb0d82023434182e70cce4dcc15155018e0a052c2ae5181824e0cd48c087cb07ea1e4425d808d034d1c2e3858602a9ff05b41cb54fd86ee1c52a7dc6fb0e4953e618a8361065953de18a836129eb084419654f3894a3c5430354f18d061afaa77c055017153b61b288c51bc553a618a83650659539e2768514a89b0fbca2654e58caa1aeaa71cb7506c2304a39bc033003e1cdaa69c0e1019e534aa70c0970949536e2d094d98daa1c82a6bc39929ab0c7c1c854d386124ba239bc3f107c61cdaa66c41f0c29532602a80b2a98b0d0c44f892aa983391419954bf90b2216c3e68827294e0cca8cfc36d233d52ce2d385dca94f1b3428c549b8c5e1aeaa46c20f2771520e36e8eaca4f7049c93d54818806479a8abd15722a6111c8a551f3a3e60e6c717ce2f0e514e1e1cf9386907320e49b7547780fe01f417a94090c4a3b92a3ac7010dc951a60678494a89f0a9c35f535f873e4b8a8f9d1f3289e4d7aa33d2090711513e1cd87290da24662a22c01f0439510ea178512a81b00bc3e953ff86da0d9459553fd823e0cba9fcc72f18354fb61f88494a75f27d435f538d8aee1bf42ac5215a42a4bb29b1c82710b14d7e395935389ae0b849a95355a84216429a9c28f006612529a6c1d10226063a9a5c2010c294d26447921f10420cbc9a1c6cd0a294cde37b923c9c4f179c71348878df64caa43ac88710e94cc6277936f240e144a94dc0f925354c763e3883c907320e49c753018da21c82974c4d70d7d4b9e9bc921524d54b0e2f492dea55f10c431352ad8bd21bd439f5293880247a2947c3170dea1794998527f86c224aa93ec365125549ee3e6892aa4eb1064921c2150c29490654b8127196148f6439886aa3e716ac2ee51ef883212ea8edc0632485467e1b28b2ea303530428d51658c863fe28adcdf50e55455637d8728a233043409a50f58dd21c82876c72121c71b4439450b18c6251f2844c5b3288941f607491daa0c7071c91e47ab838e1eaa464c0f31191035e07a80d6a08703cc956498d8c7e263280cc0ef03b5403e26185c2a01715d49ff5009859e4d7a7eec4cf26853f660e993488e8303cc3a04fd3808653327e5c24728d13f1622c94b29f67519ca4641c98392513a7a9c5ab1ea53ebe375907c9f5b133c9fc4fa781da4ba27cdc5b326993e1602093549edb03b498e4275859e09d2448c0f71121222e168888a911300e44444dfd83ee37f2453c05d114d1ad625f86b49ec7074c6f74f2f80825382796c5b9293523362d888cc9e570de44594ef38c624ee209cc06302713ad607f80789d5b0e641c8459b83a6166a74fc379206939de0e993449cdb19cc8f94e6985be467a724c9311c7b01fc04093789c77137417080e29c7338e4724824320e938e611c823d1ced38d610482a09c5f1b741c74e2b84220a82438d37504224e344384e29863e0d52713c20f2885388e4358855041e180a357c08301021abc3354e1f8d06515270ec6371f95386e16d82349c2700bc00d821c9c1f4abc00180112531) (ReplayFast.packedGroup 6 0x1cbc5f889590bf5267e480831f0dae0c4c47c8c1b0e5e5144b0a899f09de583454c8b230422378a4cfcab916522f7410894ec92032b0447c94db2c16267c480872f0bf7301c55f8b2f0422467c18a84ef0de60cb43e585fb2b9d2406397960b29b6240455c8a9909de5832480d60b2c0a536c1ce95632a9213bc998960d12024df4591560d8bce5772aa4cb290c920d94a3fc3152b6d267e47c899f183723e4a6d85e70e5e306a9bed4510da2577cb064c1b8b660e745f58ab50422571c5f486f109e251fc59295490e064df2560d4db11f2589439793a517e6302460d8ac1042213bc2f3947f1662582e381960aac4b1cb447c56238e5e1cb4560562189de13b45fb561f8e5a32b2b0ec72d0e5e2fcab04c4032c1123e647c86d72c3716cc1ce8720ac331cc460e56178b061c4ab0ac6e312b3171c4ac5611a4ee1392b07c5770bc123e6ae388f8a6ff4dfc06155f988d633f2ae3c5c91fc11efe3df82a2a887179c10883152b8d4ea62c193a891f358141ce95630b6623e41e883d3071e0b64144801d004a510caf9d3f12bf206e2a21c5b31fc217842e580e3014a057c06c48f9873a23e437d87032be65844af89443192a2bb46578bf52c1e2d6ab09c82510ae3872b08c6fb29b6337c64e8cb918fa336c27686372b3d3bce8e58ef2ac0b0e740c08390abe71b44a2848f98b660e7447c95c52be657c4b0896052887584c5868c1d19122dfc201944329ed584e2f3933117ce2b7c63c92d3169958461ce85b3192a2bb46578bf50bce4b4cb028b5aac13100461755f3a9b6337c64e8b01197231f42f384ed0806144c41288570416181aae2c5b3241952ce31789fd8b0638c24e3c4032be523e6a6d839d2ac657fca5995f12c121cc4b0181812c165714aef960d13fa23e448d89c72c1f179c969560d9fc2172c07180a52839577e34f8726ab8b33c45878ccd2bbe2e042f395c4a5a71be496994f6ac1352ccaf88bf5183a30042f3960b2c122ccab05c39d0b665812b04c6f9062a3bf42008bd6ac0f2fd43988cb0a967536c2d9839d19be327465c85e709da52ccb02d54926fb4df40ac85e0a9672dbcae294b2ac070e741c856018b963f824a1c94306be009aaffc39d2bfb16cc97155fb8b961caaafcc3d12bef057c2f055f58b763f82af9c40118493de62778f78abe313bc2788c94abdf009c4a1554baa960e3a259c5b3096602947f085cb01c5536e2d985c729b55086a109194abdb1b34a9b55cbab960cb2a60c21129824f8aaf5d1f707ad57a633395e7a842163aaf2c4f128fd23164628602abbb1bccaee421b8066086aabdc5bb2af5578e1b58c0aa64f09a41e883d306be0b9c993832cabc349dc27055dfa9ee2e026f1c4031bc64d8c0614d71858a35c2aeec31506ca1cfc77e85fb111a0cb42ff870ca8ff0c541b2947eabb70e74381837326f95766a178518abaf56143e148858df20c5444255d5a3ee0f4aae9c403080230b2ae8c5632b9f209c06155cd8b0238c2ae5ce4527c54dfe9b193e289434dfc25047498e92214246ec8dd0a31572606288490b7d4df618f937d1c51571e39f88511e81571637c92d3862a4b4aa8ac62f2a29570e18a86f910e557060b681b29eaf19147ab55bf84220bbc14e55bd86260e42addc5810a5156e62f386688f7f1efc42d55b784222342adac2e1242156ce2f486f70d0a56c61158628ab5f484426e9154ab5b508433355ab8066142aad4c51926c63fbaad3c635277154761089508a66311dc20180c3266220940b6886d2a3a0e52ad2d3350889568e20180c32b434d8c304559f880654e2acec2f30d6d50d618a84ef2869566e2f48efcab33184402e8216ab2f1bd42768efcab2b10c48c155938d0616eca7d55918d064842ac7c4d50921563628186e4ab1711c41fa84b0ab1305b4ab655878ede1fe2ac2d2050b1954be18a82092a5d560e2dd86672b031a0ca7d557f89aa123aabec3fd23d155ee3418724aaf307bcaa649e986e627a2abbc6dd0e4d55d616c83d2aaaf162caab8590aae7225438655718b76162aab7c80f104955b62779194aad70074019841eaad32f341fe8bdcaacf18fc3298c36a3df1bcc3778b54815716e405591eeaa9f0dbc1b1954eaacb0c941c75563810e0e42ab0c4912abf135426b94faaaaf05b4aab555d8bd21a14334555b85b203f4186555987220e4c0448324aaaf16eca415555810e02241c94325864a0c9c01a55538de61bc459351fb87260e4404486dd23f5554607080cf0619520ea418728aa9f0dac599554d85b20a228fdd1fb0726552e1708726aa930c7c381937d06b9551e26e8726aa8b0e3c73686e4aa8704ac91781daa48f018c92355418fc21e52a9fc3731c5154de104832caa67136c222552b8dd25142a94d1cd042d54860b694d4a2b70e648ad8e2e918b1b1c462516b80a602c2758d16b22fa1134758551f9c8a4ee2a8bc36b1839540e44394d38b5e4e42a59cb01181653dc5b7537d83ea0e3a8f9c6eb0b6a43aa8cdc46708c211548ae505d8dc20e3a650c7c710aa0ccc65086069c47466c3864ca7aa0e4f8a650c3f5023e14aa637c05d00b214aa443c887296647cca9594d2933f1cbc5f84887a966124c4438737133e388c637888715d252cc24983e307e20fbc00f803309220384650821f04224df4657950316ae329c11b8c3907fe41729bece23133e))) (q (ReplayFast.packedGroup 6 0x1cfab48c31d074e0d0ab20c697133557ae18186bca7030e6c9c055bd86e60d4aab9d4dd0c2952d69c2828120b952763a7807481af010406b5009838e4022a16c5bb2c8133762d68cdca6a719d49a943f787360fda7e9c0eb1fa53e160748f849bd7169c6f553ab8b524eaa992c5af28594a6637f837703e534d60418d34a0870194a4e4b7d897e4c925b5c06329692d8e0df96429693117c01f80749107410c22991d11106004c00292989637013c90c4a3186020bec07149c38b4e270a48ac4f102e61632489c12724dd1c5e48a89130e2e28c42ee85e10b9a172c2c18b7f0e5a2df4b4991f70d7d28c658d871723aa2d8c2d385af0b662dac5ab8a3109e22d24827835f06f22dfc37881270a2a2d0441386532ae5413e38f83d096932cbc5a485832d2d2d2658d85af16ae1c5c8ea8b630b4e2dac2788b412d4e20b45a485de96ef016c20f4b498b7648745bb4b1b8e2e47545b185630bc216bc8278b568e2f4c7c5b18b4916fe1bec8aa85830b76171c2f0871716d61c7c2d785b306be13c45ab8a31024e2c6c28a904f8aca2d0258dc81f105248143e6858d24de0cbc0b695bd16352d2698f8b632d3a17842ef871f0b4e16bc2d985b10b7617342e58b6b16ae5a445188b4909e257ac410883b018614542c6858b0332126482755eb8de2223cb4c8915122657acb49569d8e5a2df4b4e9692ad4f208441d96a70bba16ec2e38b6b0186162c1fa83fd08e212c45a456a78b62144c1fe8b48ad3b4c7c5b1857f16ae13b45a085630de22454489869d16ee18f4b53835f0e1a223c4468821105648742dd87291fc21b6c518969d0a295a9e1e883d50e3e47dcb52c5cd0bb957ae8fb95eb0d820d7c317870cad4748948fc926ead431c9c170954b07265a7e08c818ead3b047c0938b572d3715fc6f053938d3a4e4ab4cc72d16f95a5e3978b7ead2b0e641e856938e5e2cbab48cb570ace2d8ab47c2c1057e0bec147568da7420a941e9568b80ae016c0d75637810a022c25c455f810e022c2d2455d9f663a64b1b8eb6829b05342af910f0ab959be07d80b4a20f17bc2098610a07f59bc5fa43bd877a441c1e3903ead13185c30985ef083d5a1e39785faad0b1b8436c8356ad0748fc3a65681835e05ac0b18579278959fe1d09350acfb13bc28c567b89f613fc3e956798be2084c30956778b7243d2b3ac3230fa559ce2f89646830700d40c19558ab1b1c14ac65671857e0b0417e828eacdf2f5c2b28c00acb31a6cb2c86beacdb09bc14e566b8c7e2f42907d20f0ace15ac5e5566984de58bca0b8668accf1f3444b870caccb105425d56638b8a176ab30c41309fa14aaa06d40d050d592630a805b2c915936045964cac935924a665071ac3e41c2b2fc0c701a60c22b2ec48f0bde3b72145c2d9051541c62809070acb71cdc247565985b20b7433d565785b20a1ab2ac26f070958a62f686132c52594e02e8610a46b037491a4fa7808a3e9ab28c1ef0519566637081f12b31593e13792e6a6d700bc9b5499f9972267c665564d87c600d2b25c4930bde59261f18614ac8f007401994ccac8b04ec007884eac87041409d5641899245d2b1fc66504ed58f61f7848cac7715fc296426d84da48eab1cc35502b20d7288ac1a902d5443e26c843e9cf339e4887844d222958de2258ea4a9c757c4a718c9cac6b4ba42485615807601d27e5d6151c863f2c82c563386d63002b18c20904c158be104926aac5b0d6408b86e4ac5711442358e80ac5317b433f92870c25589e0d58720ac3f0c84b135615ac3e5852b13c323006958961718230ac3f093c11c8e54aa033a1c890d0ff0486430a2adc7050a0a0c8c3724503829654042ad8503087d40e61b58bf4915b02bc4565033a24243f41e09038877b0ef41df9032ac2b42ac7e58e6eac1b0ca43724e0f80ce383a9f2d3e504be096c1248e52ac17043c08886e4abe75524855824b1cdd53f637f94fcabcb07ac3d5508981c6028c84455db86d6307aae7c2dd061d5526122825d1ca953d63748350a9db1ea43ca54db8456098a9fcc2d9061912068e1935d090221a29bed41f264d4cc6998856b0ace2b22998cae10ad22b1a648cc910ad6159c6224c91987215a464853278e5a1cbc5ea8bff0aca2fca907cbc90ad22fa2646cc8d0ad6159c61f4c8d991a15a461951ff8ac6301a7dfc5b325b212ca7ded4ad0659385e7df8e1708a63ef27cac5e71f29378e39693f899bb06142d24c1b84222c22603c5b30bc12c2e1f084409583179c333499f88ee31e2259c4b3120316cc47cc57f0bc117ee0138990896717ec48088f9133e587c2fd839d23f605b40c283d106be12cc18986dd0e5216ec56084ef0b1a20f43e3872d29ea2c2a560c72d19b912ce1ce83d323f606140c085b3071e0b64144801d004a00ccaf9941b1fc221a421184b2933f17ec480899e9533223c38649018b660e7448086d70e41267e47c872d0bce17ec1ce931f23f64e94aed816d030a267c18986dd0e5216ec560895923fe2a62560caeb16b2326c64982112bc9267e2fd839d07a647ec0c28181263e576c47c872d28360e3c16c8289004a00cc4cf895915324cc4b068b4b1fc221a455284b304220fd49bf4a99ac1a2db24cfcaeb16b20c54108932692b313bc2768cb69203506c1ce9605071e0f4c17f82891fc2009490745fb91f22404371831f133e) (q (ReplayFast.packedGroup 6 0x5de406a80d30d821a92465c089010e39acbc58e249173232c32088b88fc718bc3f18de713b625a26f3c08501125e4c0db839f0579276e48f86e90c5e0eec6f3893f074e276a6f3c02101a2035406380d3121a0224043839725820dec37186dd2e1a3d424edc91f06ce0eec01080d101aa031c069890d13ee0decb8949bf87360af222ac4551307031c98a47e39c620584a4b45738112021c60a445588aa5e24bc3861f066e034c0428019011200ac0438231043a38fc7288e211bce07a414b8e5720121f8c13a4455af12115430f89db0c3e260a22ad78700520344069802b046e15cc708814f0a5e11522b9c0d3005608dc0458e5d098e02146f380871c42022472880670212395c72f8e2d01da066c8314455805a006431797990c6a115422589e7137e398472c857308455e664ca950512f15e5e2918422af2b5dc4bc9c089010e5e42960c089010e4b02bc8c39907255e3e4b48731140d5e361b58968af170e04746578981a6006401582311cb608fc10e8e46af0f276c4c1c64b1305513e34b944f2d6d5e169d384b6865300cc0188328af0713c423b95c310d6199abc0c5b72eff0e8487a54dd8b6a1054a6e92b0aefb00c428393672dd2167abbdc3a32eb15de6044808b25f5490e20d924287ef0a041cd83f72eef0afc07e80b2aeeb17c410992b086370c6c090832e9a9b0dbc1af811f0e361c7437386eb06d635341eb8c0117ea049c52a81b906be1b9cbba954e9a9b1b9c6a697612ed135361b5832b06be1c743738d4d07a230026a6c337023e052c0b180ff2eba46d49638d671b1e35340288d1f1b12127cb5e577582964b1c0b157658dd25d92bb7cd132ede375abb9c1c303c15dc64e881b6aedf114c6e5576d820a073409d576b86de58cabb4c36316c95d9e37486e70cc13c563978bf8894f129c78a8608aecb0acc10c57638d960cb2bb0c71b25551f163e287d0aebf03bc03a575d8dd2013c10e81ef04321c7496391b705795d6e3fb8832aeb328c41e957578bca472e8e58600aeab2fd43968bf2aea71d5c797575198761cb461e47ef8fee1fbaba7c4ab08495d363ab809aae9703cc5a45749824e299aba3c72f241d5d162e9932aae87014492957418dd21bac929573f81be471ab8bc0e303a65c5ab9ec73118254ad638d871d25695cee2b196bf8e3617829aac0492d7d4676af48477233a1b249aa55e988ee57a2b9cc317071309bc1c455b18dee56c2b9bd2712c615cd61c68e772a895cce18a86f704560d8ca9b86292e6321743e1572f81460b02b96c6eb07464ce2b95c20f06c65ca618a88d0ae4f151421e4e4b9c96115c84b572580a602e2b91c5b5082a149a2eac7010baa1ca2859c1d3072139ee8598e7b1c9d42ce8598243047a41ea859d067049e42ca818c0f301de40c2b90c06101e20b14062571f8dd616a43905543820a06fcaa1571d8b4e16cc0c7571b8e3e0af2404c3dd08f62024205566f809659ba3a4c4ef0bce100c30084770e9147f68f384ed23f950fe278943eae2b0a041c9838f0dc204647b1867e9dd35c54774819d1f995c6635c8df48223043408885a0ae2f1c7438d81b2ae2b067c7744ee5833e06647725713a23e187c85a5691838203dc3b54fd18d4a13743944f5b85c20a3a7acc6f704565a427a8cf591eb63d4487f823921853d6e7ad8251047e42aa7add06f048a41627accf5904b6095412490569eb33d4411d824d21653d4683d9067048242127a6c5b50a593bfe1ff86009abf3bfc6af819f1a353bfe0ce81991a393bb6776819d03323bfa776ceed033e3f4279fcf3f1d993bee77d8ec09e933b4c7a6819b1ebd3d1e7a3819b1eb13cfe7ad819b1e913bee79f819b1ea13ba677d81991dd15c2eb87970aae23006c8da4aa3841e0824551570f8c7e19243278ce2ae1b013ca94570bae1633ac31d8ce4ae1718dc3228ceeae13192c67557078cca261297fc0e9033e3cbc97f81e2921b24340715705807a01d2b81c02d08415c06084813aadff0e840da56fd83fa0a1ab7dc4d50b3a5162910c5690de2194c1b7870d244254dab7cc4d528b15bde2df81032deb16140c756f3859248da02fc60f00bd3e5e0e08f96ade30b4c42756ef807201d2b55d6ab03c15bb67f185af0afe05ac2ed81650a520dcc0ea96eb822e053a1c3c31d070d5ba60e9818c9dcf020403f8ee68ecb06fc3b2924491f316bc47c56e7a8aa06da3fac7f50ebd5b960278611043957f61d195fcadc703dc0ed56e1845a501430a56d3889e138234ac4d10d291cee1a296d300c61ceab6fc48b26cd5b762d385c70b415b6e1718234adb30d941b68b22918b049c49546c38d862312b6bc4bf09c55b562b9871295b32b643208ac4ada70d0c1a281cb02755b4626a848cad9f0174b26512180e257cc89056cda45208cab41c03b020e0664077817b2d0601d2b65cdfd088a5694019834d04655b260e685352c85517e266945ead8f130429b945ead8b131c1ef8434ad87041c0de817aad83044c7b1413f839a04fab5fc3db0892144420456bd9e5e4d5c09c56bb8bda19eab5cc6970d795ade34b867a906316a441856b5845618b2401c82110055ab60e096acad67083c85856b1830a1b8c1c856038dba0614b0153898b6e4e22b57c675091d5ab607781d92d57498c03a56a9889a45b2b53c53720c95a762db91f0ad3318cc9dc5697862e) (ReplayFast.packedGroup 6 0x74c6c24d398dd6359c6c48d1f1112065c0cf8d391ac3016c09a4141815a1ba437582b31b12015c0a08d2b87c65d3a0a0c0ad0566362402b80230dd21bac3538d8d028201d401d8d39026a02bc20e4141897e1ba43758753103a138c24b841c815b0bf418182910d4e0fd401f8e1302820acc6c7845f00ea1d3c3a98817015a4c646c640ad856601d43a5877f1b1e0aa46c080230dd60bf43538801103a22446c984d51a5635fc79680ad026a3d8c69c8d61259e0e046c34d7f8da612446bf867b0d723652695c5850b3a34ac6b04d7f891a158401983d91b1608c426084370c3e35fa695c1bd0dd601d4b4187511a721e6c0298135032e5b8a0a0c29106060bf4709803f07ea008c38d871d0dd61a9c25d81411a5a347c22f82a51ba601d43a9881d112234bc87184dd263234ac24685850b3a346c0da81bd2d0637a468b531989325b5a871c6d31a6619ec262957f09c61264695414180461ba43738291262a00fc87181411b1d438e01f86eb00ea22243a68197033e1d5c6f492cd1a89384e01f8d671aea49cc22f8d1d028305049664d858dd21c7418289f5256635360428e61057d0506a4e8758804705040118d0982be5afa0a0c2fd005e1b4436b802302160c0c37381412a9e08c41ac41418046042c3748e131b0a342401782fd0da21b5c1ab82371a99008e01186d70daa050408e81d321c5353611e8d9880471ba47098d09004600a44fa93070062006c3538d4d1b1e12f437486eb084636248fdc45f26322d226a6cd09004600a44fa9307097a1a9c01e93e5285235348fd54298dd21b9c32e53e59a121ba437382570cba375a98ac65d1a994c1e07980ef1ae94826079846923f7139c94a80749a13006c18291b51a12343a686cbcf1a171cbc62d4d098dd21b9c684865d1a15342667d83031a2a0cdc18281030d4e3434085810d19ee33e40e292450efa20746844d158dce0dec68a4d09825a342407b84e89a2b553c6824d098062006c37486eb092e10940598d09093e33ca686ccfb01ee1ba47098cfd060a006c018802300521bac17e86a721c647ec35c8d15098a482440a84e3092e10946848499093e343467984d52e2e02ca904cd1519ea00c401180290da61b5c36a829124ae1d5c7c28cf3055219ec68082d103d209dc3328d0d09aa21a4071859d028204728fdc02300521b5c36a91c703aa074c08e5121a4ee138a6b9c49b033e35ca6a6c3051a1635348908dd71b86372422c933f1a1d473ea049405057d44866a68d0b0d764b546e14d4d9a1635342328dd6a147055c1ac4d4d9a1635346874e038dce0decaa78db49ba700cc00f942a9a9b342c18291b500a2370c6858305236a375c00e86d10dae1b9c18184610d76374cb12816102ae0d64aa78dae9a170c1435d8d0b08ba111c22d845f1b96376c6898161236a01346da801f1a8e353429795329a17380c9638d0b20d6371c2358d08a0d7015cba04d0baede11442358d0a9c071aec38d86e90dae1c74375830505fa428c20e906b096e0afc33a8e0307c6135c9598423003a0a3c8599502a147371c23584671a123714bae81611b1209546d4506b8e361ba4375841d00ba12dc82ac3e308451a461688690a04721ec5b58fc7802610d27a8cf51210a430c11e8e869ea33d44125823f1c853d4682c82571ca9097e7a8906704be38fa7a8c25304aa398a73dd3e52be6540272ec1d30b2a0642710d599043127ae7d49067067e422a477c4ef11de162a4adc1190319239673d89eb11ca256c73d89eb11ca39024f5ce7b04a2095c11f8e5292b7091471f493588a6111c74e48df88ba45ea2c9c4a90b265be22afc6970d7500860108f510abe22e6397895a8abf237c4e8862f1cba22e40db83731ea25de40108019011200ac10b855f13d624d4104836f04de41aa45cc019005622e47104f518c7e00827a7c5e920a93d2639789469e7f05cca144f3d873247ea794c097024e069a789c4ed0ace1452450c8a11e91257e3978f4512bd3bde4a5847712a53bd62da84152c6d3bae0428089260d398600c802b04393976794802092c71cbc39689629ca311dcad6858a9c5b0b3c9254e218732558a708d2090b210086010802d003200ac01491ce876718bc22c83b2804352cc01049979dd63cf2486cef51f8e06747a748e58496097412b905680433844a0d802088ab131c4cb40218c5e115412f8e2111ca008406880d5018e034c486830906f64482710ce111c42280422a825d0496034c06380890056021c60a893f1c5a0c2447e826f0462428a716c08500320224015942b06a1384622a824b01a600ac1188e109c4b58bc964966c9c435de44f3863713ed384646c8e11010a021c7898feb0336408a708c45508b226526f3c16f02e248ea4edc61f1d55115622a862f29fa27dc3208994937f067477b48f1873e1c561b983d088ab115438a80d3018e0c34bca83089173085c37086128e2b1c5496088fe8e2b260c47286fb010a021c31787130e2a057c0d78dff117123961bd92c101a600ac11b891f12d224fc4fb8361074e5c4a465ceef1e7d1f8e0428089137d157e478864111c9115622a8de70fc6276c22a9779140225a448f80d3011200ac043862f13ee08dc2f488cb127e0e5c1c986e30dc21c7c2af861313b20804a7c87c32a1e13c498f89ca9197232c1d3861f1cad276e22a862f2422))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3a06cced105aa189426780f90d62090c6ef82411d8e05847698ebd1a3a113c40b881b249a212c21b84390d1e0f641ef86930a66198c7678ed509aa03642474d2b89823b42692c0f51d79201675d81bd1d791ffe0e18ebc8f8314bc09d40d9837606fc0de8eb91d76044c2ce96c10fa60e7406c469380220b2c35880f90982019c8d742f9a8123b0a0bcc4c100ce114475e8ec903820be49e4801102f10be634987c11d7a09147608ec903821ac407c82cb05f20a4426080670ffe4934425924f1fba020433181f51d851f0675e83c11d911a4e30d82cb0d6213043e088050d2534660aa81591bbe115c7694d159d7a34460e08ec89a1f03bc75e4d07a36e3afc0aa823b1d8d34060aa8ec693db27b49364cfd8a524e249d64cfba7261afa475c8eb1d32114c8b448eb888e113475745499dd223aa2a1c5490a861b9267cc54d0aa248a267bcd8f1b12127c68f4cf597ea049c52a4cf38aae1b92443c4f11ca1145e2f28e50877b2fac5ec943f17d10cae2dc84b085fb0ef481941a9a7c23e0209cc1391f1612747684139893e126476740ad806607e4b238424804702b4011813919f5051e32e86ba8273008c373830302720decaa78d6a8273008c09c81612e7635da09cc0231ad65afc69680230da21b5c0ab83591a56359c1958d36804702b4182830300460cdc68a930f06061b9c01183372a9e0dec69e8291027234940568d150e36051c6a881570bc1051e0cf8041037e41f209cc30300460cdc0568886804702b4148814700da34bc17e8d0f19ee03dc0df802319ea4d6408281391a0e33cc3ba82a90566495c6808cfd03d2346413a84bd098633e46c281d31a21008e69780ad05fa33dc687814700461c748e781bf01ee1bac68d81a9032e145c67c42fd828e0c1417e92b89a57013c6954d2fad7e051c05682fd06060a440ab815902a6341467a8d07077e07046978cfd24e634ac6798037135d34be36882551a261ae43934d2d809a0c148da488b89b6222a695c6e903da0872445d625006611120a3c147060602b467f96bf0da21b5c37381611b32428caa74147815a1c6c37486e7060a0c0c445806b1a5634540a38d8501aa177432e973e9a57222c0ab96be9a5306fc29b813c9a3b130422784e69117222c056871b052234746948cf719e64d64afb8cf49a53222c68e81612d7d349e00f843e9a3b02b436886d70dce0c14181829106b2553c68a8d251aa24d649878d3c911750a405682b311164b1c11f8d1291174b1c67e4887a58e34523d4c105249502b605688870f52095c6bd47a98f521b9c18196bf02b2221c6a5815f1a6e04146b681cb1a4e0dec19b86b91aea4c1c6be84c51a31221e69380810f525afc0ac8887015a00f403080ef1116354c0e082cf1a3a1ae46ac8d5d098a493c3a780751692114c6aa906b1aad34763d496bf02b2222c05682571ab5222e07780ad1a4e07a43d496bf02be221c14881bf1a3a34fc167888b04ae351a445c08100c21ae46a28d49098a1d8c92792570e9e09dc5a486651a82222c6a14d1d81de02b418186e70f520dec19b803d0dd2347409c4d2786061b9c3d4837b2d7e05640af8337110e0aa4056803d0dd2353c69d8d69027203bc68ed1d10ea24c5403a4d19810238b2684c5cb26551ea644380230dd6346468e8d6b0f5234f40778daf1aa2346c0df8197015e076c9318d089a3b094c0564d19815a01c408f816304a61ea6035871b110e0aa405680611b3e35ac0f480ef1b5e17740ea8d85097a137426c8db71b561ea4229874b2e091ea6168808105221ea442782770376070c3328d851b6613546d64d098dd21bac5a48d2a910f02b401e83031a52349c07980750e961dcc4438d2d0dce0dec68483371a2e5afc0ac8d1d02723462696c2531a49221e69380f31a5202b401e80750e9a1d5c1489281259a125c44382531a59221e69482911112349c07980ad007a01d43a68757259a4a043a5871d04020afc03080230e36221cafb8d290522349c0799281092e02b401e80750e9a1d5c96686e90dd610746a04887832e125c03e871b0dd61b540cf8d731abe35bc7b183e31af235b444384c3039e19d442782d71af934b637486eb1a5710746d44d279a521c740568201057e008c37582911a5634bc09a801f00b634b4073928111125bbc3a5849701ce01f4030871b0dd61b546de8d751a4e07040cd88871aca19d47b18dd91baa0b5c268884e9a5f065c4448d2c9a57351469482911a5a22240cf8d749a531ba437393149a4f370c24e8dce910f123cabf849301be221c690c18d0b41346e02981349117015c37486eb1a55050624c93190cca2054403847a815b0bf418180ad01de039c6b392731a3902b637486e7262a02b437486eb05fa0c0c14881411b1e370c93982a500ba34b46e994952501050605680230dd60a440a08d39111635bc6938889032e067c6f48d4091170a946e9871b0dd21bac148805d084a125c25b888b25023472445c6e900ba08740f681e5004a1bac1528dd3084a125c01182910d4e222c6f492811a46348468b82cd007601d43a587530f52207413b889109c635fc3318d2f0182346c43485852d05222e37486eb1ba6109424b871b0e3a1b9c1818291032e06d44448d231a4235fc40b879f0496091c6988d250d72494c1bd8d331a520cdc4454d7f8d4e22442718d2f097a) (q (ReplayFast.packedGroup 6 0x9d687186950cc609d23d0d1af1d820ce401892ef1d9a1e84763823b01b2091c75f8ec5236e377a3d0d1af1d82189403281131d7601fc87181c7249e1d3c92681551a3236cc6ef4339822a044c26884cf09963b547668ecf23be10f213ac1131d76071c8d78ec100ca045401792391d8607ac1c087a10f5e0ce413a8ec7052205546ef823d26d63afa3d7c07f21c6040c3d792570ef21d8c0be84cf0996161476691dd1d9d48e6147945705111e8611787a10fce40228d7c143005e08da871c2c32086428e017823083eb515c0fa8396a0873b04819c2d31d913f7611e8ebe9f171b6433c4f8189ae19c49fa4e2da3aa00cc220488b8386357a2a1c2dd01c613747d242f98396018c6e98f810a861d2c3a78773027a4914297800f1c5a3b644458ecd0982352c17c45439ba6345c5a48ecb07ca01d422984691d9a3b4c116854308813e0601e8d929c5b131416b924e9c27019476180810e9634544274e0187825bca6e1c4db00be0b746ab80191d6935fe04184c31ba63af429a8dc28e6b14d403280830386130c6e9805f058e1cd43b592f910f6065c42696f71d751ffe29785850b7d1d866a58ec2827f1ffc2298dd3099e019c1688081018a1dac8e888010ec218947608e1b066e35fc75c853d1f8e04fa3b0c08105a2133c0338dd30ec137661dd8dd31d7a070c91c8d7c9aeb0b44b1f47ab8f563b0416d830f061a0e7c8e747e584a63b1a3d5c4c11ba6019c02f86251db2137416e86a50cc63b241db92b301c63b0c04381eb0f563aea1dbc2d300d63ae40e5833f1c020eec1db87e50fce1ddc6ba80c499f349240b080cd1d8e4fec4b5c2411d811df65b584348ba3443c274c01f1d6a3b1469e8ebd01ea0fa4767808307c23b2c76884b5027212fc9e18ed308b613844b58813109e06fc9798eb8847f017c16182cb1aae3b120a4c23f048a3afc8db8ec480bf06ec67c8ec11da2017c7668dd302923b540ea81d31d723b2475d93d105a60cfc03f924b097e0efe9d38ece82933b440a48ddf1d7a130c6e98cf91d8201940dd84e91d7207447648ebb05a601fc062879b03c20efc68044e99da2130c75e8dd300be3b3467c8ec101be3b24169833f08864e9c2978ecf0106476a0a4c1491da2017c76680df08be46ac765414999f23b04768814909863b5476481d51d720cfc75e81d327a2017c76684bf1d9e0fa42628ed91ba64cf43b2877d1bb2207435384e9092e15842e8953282933b446e981489bb3032c06e83bb07820c3c7624dd58e6222426e9c0f71d79052675e805f1d9a33e476080df08864e9c2978ecf0106052475c8dc3a0863b226d9c075001210da02fccf91d8236cc75c8ec905a606ec0e88ebb00fe3b4475e80f703aa3b540328dd31bbe114c6af86a70982493c9268dc31baa10dc11e824704960f6c75f8ec71dae017c7654dd59da236cc75c8ebd01ee074475d807f037633e476080651d920b4c0ea8ed51ba6377c2298d5f0d4e187c76b91550cbd374e6d98eb902ae370a6e7c4472609370e6d98eb903aa177a6d9ced1098233e476081bb1d7a03dc6e1853d1daa074c7648ebb27a20b4c19f8db29b873b4475e84c101ee220c6ef8dc31da6032c9248ebf1af205847634dc39d7a3b440dd80f71b861df43bb881d0f32468468e4dc399f23b046a08d289b7b05847694dad83fa0a3a6a0c33f1d9133e66a08cf89b3f074c3944d418196037495c4cf981ba377c9fd82351d7e350475c8cf91d7936362d7852a99f3037467c8337046933e66c68ed71bbe03bc76480df01ba345c6cf8ebf049e094c7628ec71b7a3b6416b8dad1d9a08c4a0496cb1d8614bc67c80811daa13448ed4dbd8196037435c930b061e50246dbc39f057d36b60dd82d7099e36b429e8ed503a63aec9e88db380fe492a6d6d1db01020be26cfc0dd27f536366ef8d8d04ae364ea028ebe9b1b3b1412e8dde9b0f0a941864d85837e3af26c0c4d51da935fe16d9405046a350475f4d7d81e65dca6bdc4bf07ba11ea6bcc23b1d8209347628d7781fe0b6c95c4d75801e491212acebf04aa3b1a6b9d335087d35b61c0817c9ad31ac494d4d6784a23b126b2c6b31da1357e26191ae9abb13147684d5b902e204c3bb96449ab34f1c21f4d5780d203fc0714d55ad8216749a8839d0329170e0e185c29aa73b440728ecb27c22d2422f92f49aa30704164884e9a9f01c40804d4b81020b3c9274d499da2052c26084bf1d9a350e21e8ece9a83094c11e8ec706963b0269cc3e52795344603384bf010603dc6888447089e3b2c76993411d8a34f46a0884f1a7135060df81571d71344607b8067097e020c6a18ec51a7a3504688924e9a8f0e749a84d439a224d049f08ecb01fe03dc1ef8067097e020c6a18437249a205c92796d326320b0c76986a702c20c341878d45873e0f426a1d34127c203fc6a18ed302c249248da8ec71d7e007411d82271d81350e07b83df00ce12fc04196d3102a204c40c8807109e1e6c23d82c303c21a341dd928b1db135066888d3d097e4934b6280f700ce020c4278795102634cc07b8ed31a3a14dc3538eb90cbe05548dc4d3d85860b141638ec3280e3b0269cc7951a6534de7698d3382c23b1c697c3c703c134b635884e683ef345c00e803303f207dc69680cf0066345c2228cf90bbd34b62a18445019e46d23d9cd071d811a4e16882770f66) (ReplayFast.packedGroup 6 0x8475e806900be0b743d9830f1da2038c76783bb1ba6130422884dd07be3b5421b81c324ca1ff211fc1f71db20b8cb1293fb003a3afc8da833b1dae03fc6b341f786763b5c11f861b1d9a18747608255019a07dc118425586763b5c11f861b1d9a187476091b5278e349a11fced102923b3419d8ed702f23b1411f8ed302c246dc12a423f85ea0524766833b1dae11443558dd3099e019c0108d1d102e2074926843708720f7c29985371d9e3b5475c87e509aa08fc3b542519b023b3a0a4c25106763b5c0a493c71d81094619d8ed7004201a403c834b1d8a09141288ec11d7e013c0f6803507c20fb4b72434b86763b5c010805f01fe4aa40a48ec086773b446e98ebd069e3ae40df806306963b1469e834d1db20cec766945d274e00cc2748ecf2c4a3b549f98ec10f2a35fc69b433b9da23af46888ecf069e3ae403c805f067614f476a83bf00fe3aec7b1859d1a8e1f4a1dfc34b1d8a34f41a78eb900c63af40df8ed11ba613044278795002234da19dcebd069e3ae47688dd306963b1469e80111da613040df83bf2046476c22383371d964cfc0b080cd046a3b1c19d8ec0877f0d2c7628d3d069e3ae47688ebd037e374c0088ed3001e04ec3bb87991a65004626081bf089e14dc1e3801120450d361a58ec51a7a3b446e98ebd069e3ae40df8063098a1ac41df8ecd069a3b4c68e85371ab50f1e22787a0877f0f1c04183be878f17447688dd3098a0d3c75c806306963b1469e8ebd037e1dac4268683078e1d9476086b1252e125c39a8ecf0efb10f43ff85608e6b0d2c7628ed1069e3ae475e87351b791d9668b8d59278e37f471683ed0886563411943c79da213141a58ec51a7a374c75e834f1d7206fc0318ec7078e20143ca884f0102003c1208ec30eca3b0419b918c8697260c4058ed90efa46dc1a58ec690173b4475e805f1b861ecc7668d111d9d1df64c193411d960d3c75c81611da61df429b85351d9a17462e88ed48efb3b44769845b1d7a13146e9834f1d7206fc2ef85d11d9a34441ed877d1d9e135411f48059a4a34ba3f3c54b0bbd1ece26b82dd1aad0d3e768834f1d8a35dc3d947e59d7a017c0e181bd1daa355475d434f869e3b340ab85d10bbd0d3e0ab81551d8e25ac75e8d11069e3b3a3d0c1bf0a6e1df21a7c35f011601a403c8d17049a3afc0f69249009e00d406683ef08560d3c0b346958e3e17821a6c1611d8e0d34762824d19f23afa348c4c1088e4a821a6d1b7069735e475f43479c36501475f8ed10fca0be619b834b069a0d1c75c82f91d9119c676984571bf63b241a58eb90a6e072c811447f8bda185219cc2e3257907262658690828b070c9f940799a2e00c40e48ecd028a3aec08c811b00f212f426784cd098e3b6476a8ecf0b3a19c424a40798d2a01e475c8d851d9201e475c87a11d82438c081833f06721f9c76c847f24951f9e03c8eb921c6040c92581c91d9a1e843f38ec086731e8476081c91d9a0ce40408ec305c23b643f3c62505e90ce603c83391d711e8675e90a305be3b0c04090e305b63b1469280791d72018c76481cb109e1e541e081cb03c111fe0a28ebb006200bc04080831d8611fc76745898cea3d6a23fc4d70cea0a3c0c58494828b051476080791d72071403f81c91d9a438c08186951da213046a0924a867b4a747674145805e051469282271d89051623f802f028a0cf223fc1c91a310cf603c8eb900fe071419cc10321c6492a13cc2431bbd0726018843f00f23ae48718103097a13642698ed51d9e3b440e680831ba621ec018852f0881051619b823280f3051403c8ed905ba3b141718ec1048609046808dde81b3091476b407981b2051403c8ec505b63b0403281131d760cf403f90e306721d8c68381c881b3044c75d814500f23b1476482d91d860e0416d8ec103d60cf407090e3020600c492b923f04f205f433186650b0a1254767407980f23b0406c8ddf005e0964763834b046503660a280cd2e2101e60a280cd0036090c06c8ddf00f23b3219ec113100905160a28ec884eb135476741c99a1e377a0a2d1af1d8201940898ebb00fe04548718103005e071c0a286950f421de419e84bd09b6137426b876b1d9a3b54767880b0b0e07241ef838104ea11fa1a0c05f048a092c7628d571bbd0cf63d08779028a1a540898ebb038e46bc7608117022a040c018802f1096477c19e8ecf1f0248e44348ec30b0a35b219ec031028a477c34a81131d76438c0e391af1d82019408a811710961e843f38779020600bc68b8cf324723b0c391838120c64024372817d076a0d0419e85e30b1221cc3c683c5034d33ce0328d170cc61c8c372867319e5477e0a2869502263aec03f90e3038e46bc76080650062045408b884b0ed6202c3d08779020600bc68b8ed523be3b3c2c381c907023b0c91c86730cc61b9423f83df1d9a155ca9951df9d763e0424a848f0b5616827c0c0650cc619d4679d5e51d85212e68b884b1daa13342648ecd1d9e54cc7c08cf29097212c68ccd2b1d99212e2a995328f43051434a81131d76071c8d78ec100ca01fc8718031018a1e8476a8ed1098212fc7668ecf0f5f154c21e46718ce21c8c37247a1899a51747664145828a1a566e98ed084eb198c91c8ec2828b3b640a281131d7601fc87181c7235e3b0403283390ed2212c01887a11daa09d431284411d99))) (q (ReplayFast.packedGroup 6 0xd2e09388ee868f0c7cb3a434191d6117c752433d88ee1284a1f433b824e51b428d433985364b2419642f98ee204aa16fc56729010b66140867e859b122c33f4279816203348f5828884eb0e74375933884ab1b8436c8354845f47c418441f781fa015405a92590b7247c4939417987420f4a0a4c0f7264504fe02b964c81b30dec388816480bf017c0bc904280bf017c6958ecd1aba3b4476c84bf1d9e0fa4a2e4079819a4fea02fc05f1d7204fc07280cf01b2377c0308ec9039605247628ed103ee3b0419f824b047a3b5c03c8ebe83ef052412a8ec48293052406c8ddf049e090c0fb8ebf03da3b02116c0cd046d07de09f80cd01b2377c12182371d8105260a48ec102f3036409f82550201052619b805f1d723b240e5813f01ca033c06c8ddf00c208f412582431d7e3b5c7628ed100f301e4427924b0e9600145a480751d96114c8d58ecc80f304fc768805f1d72039406c8ddf0102003c7619245114e474476587511691017e03c80d91bbe052402f81791d9a154c3f3417983ee1fdc09f80791da2017c29780e501b2377c22984c11f5a5b1421c8ed91d9e187c76b97191d860b340bc41f780f203646ef814910661d2c09f80791d7a3b4402f852f01ca03646ef824b047a091c76b8ebf1d8e056476984692ebe2d242b680371d961434453860f1d86494c1668ecd098205e668a8e0e80bf017c03cc0d91bbe353c09f405f9d9204fc75e8ed102f23b3403c805f029e352419b80e501b2377c03081c104aa3b0411e8ebf03ee189430f8ed91dae1ae41168ecb1aa62d24767874f1bea1d82116c60f0cb507de09f80e501b2377c11e8ebf1d7a0704030934f04963b2c76b88a705b23b0a0bcc07900be053c6a4813f019e03646ef93651aa6350a09fc13f02f23b0406c827882f303646ef813f1a4a07dc16182e31db20b7c7618ed1045a3b341278ebf02f23b5c17384c50102096476386710e221afc32f422d9da207dc16f8ec305c63b64070813f1a4a03646ef822d23563b2c9d3834b1d9d08b609f80d91bbe097476b41f7827e03646ef93fb049e3afa09fc0d91bbe3b1409f8149868e3b0209fced11d8a04fc037805f03ee052426284bf1db23b3c16e808b01c50526762833b02923b0c1668ed11ba603646ef80611a2a0204927879f045e0cdc3b5884d027e01e402f8ec9067e3ae40a7852f0aa6403c76a41f782923b0c0f582cd01b2377c7688dd31d8a04fc19d806101c212f426984db1d9e3b6468a866501021dac3b487eb0f621a3c6ba86a705220c320a4c0d91bbe08f475f8ed11ba63b1409f806f03ee3b5c030805f2566094445384d909a6136c3538ecb1daa3b3c76c8ebd1d92117c04182d50382357a09fc1491d9a0cec02f8ed1027e3b3c1168ec301124acc9548ec100d63ae406c8ddf1b0a40cc3a0422d84d204fc7678ecd01b2377c76884530292017c13a8ec1045a0ce495486812e0e3b6213ac33b01b2377c1668d150e8104fe768813f0292017c04592a91d823b342608dd301b2377c03082751db20b7407183b71d910b666a5879f045d09d626080d91bbe114c6e9833b00c20b5411e8ebf1d7a3b240e082511d86384c6a5924d1b65094616c8d86827f052402f808b25523b0476680d91bbe08f475f813f060653ac8fb413f81b2377c0fb8ed70d723b64768823d1d7e345c1288ec3027e3b5413a87210562086491596bb0c1e12ecabf427581b2377c11e8ebf04a23b0c09f8ed50982374c19d8593269e3b2a128c2d928e50526766833b03ee3b5c07081490e3e0be41288341061e3b6476886a704ea473c7604275852212f406c8ddf047a3afc1528ec3027e07ac13a425185f20cec06c8ddf07760d347608ebd1da2094476c84dd067a3b543fe879b1af9094606c8ddf05aa08f475f82a51d86345409f874104a10cf606c8ddf09ae0cf4768434d85f21c7c8e742f983ee0cec0708ed726160c3476c80d91bbe3b442298dd30d4e12f4030834d1d82501475f82531d8e3af476482f90382463476197050e9e352a1a6c0d91bbe114c25e82d51d7a3b240e087411d9e135476a88912962206a0a4cecd01b2377c68b834d2a4e4c847638253048e05221a6c29103ee0cec25e80e11dae03646ef8d17069a0d041878ed91da21a9c39082a705623b0c75f81e9027e09d63498ed50cca09d21a6cd1723ad0cee768833b04aa3b0406c8ddf069a0b6418482a51fb90d366e981f71dae0cec1a08ed904aa3b043128ecd274e3b3c06c8ddf1d860d2c76583e123aa11021a5c665099600fc22f813907ba20240a085f925d50d0635c95ce8677095476081f71dae0d0435c82ff1db23b4416a86251d9a017c6ae80d91bbe018419d93a709b23b3c76a80831bb10d060fb8ed706824c2c908865e8683095476082fb1da203646ef806106823b3426087ab1daa08f475f82a51d8602041668dd8868307dc76b865f00be0cec26c958109b63b6219dc06f01c600b421f425581b20d1c6ef423fa45208c20fbc0d91bbe092c12b81499b263b0206cc33b1dae008411f8ec101b20334067834081b30524766833b1dae08fc760861f03ee3b640108ebd00d2017c12a80d91d8a0b743d98ed101c63b3c260845109ba0f7c76a84372362224206ccec10676036212ac1491d9a0cec76b823f1d82187c35382551aca3b1212ac1491d9a07dc76c833b1dae) (q (ReplayFast.packedGroup 6 0xe8c7fe8a8315221bd434a8a7909da0e6c52183171dba299c2b283fd1b0a178c77e4edd87460e6c5218ffd15061a5453c8f91151a2a4437a849709da0c5c7d68a671dba0ff4acd8a949f5b15945334f9187463ff45418a910d2a29e4276839b14860c5c1cf8a55114e3e063e68e829b0b0e8c34a8a791ffa2a0c1fe856509da0e6c521831715221bd477e865f101b17a4a278a948d2b1c7c406963b101a1c7c34a857f0a4d1a5628f8694901b0e8c1cf8a55101a3e0246ac20f0c8a212a406c3a3073e2354535839b14860c5c7fe8a830e3e3e4454491f909e220341539311152a2a4437a85e90afe3612406c3a311aa203454a944f0bda17cc210865d00a2017402b8fac901b0e8c46a8a6b073e3ff41cd8a431f222a2438f91f914ce29541b583f5062e2a0c23b92170f862034741832d094a2a34100808d08260aec2208a91281210c486c82392225485e27892ad15213e4652a92170f8647ac7c8521794aa0dac937811f123147e6b7c9390a3d70e9c8ef8a349dff18d42f28efea3bf1c0c2e387289f231f5427d926d02da5b726c2c71f10e620f47c8943e91ab0e7c1d18a5506d60e8c46a8d851519476e1d1839f14aa3e063988a969b0b0e8c1cd8a43062e083c6c28a9721622a426c2c3a3041e0e6c52183171b0a2a54a0983a3073e29541cd8a431d061f2442b820f056a46f454883f50bca18dc3024d858e3e2344ae5862f07ea3e0436048d58746235446c97751b0a08548c8857f2e4536161d1841511aa236438f92b10dbe36128e7d7230dbe4ac2741c36b1d0536162958615026636128d8c65f1bed46be0b9926f0f861f2c3ea879124da0f14912517ba85e484a8aec173070d43f61c394231db10d3e38f834ea1c7074c0c842af855e0adc30a93a30cfd428eb33926ea13b1c041f085d3087d3ebeb0f80350bea3eba841c0192e0541c684190fd047242fa831c5e92b61410e26b848ca067158ca0f50318b924f5a811c0850575403e018801f0269402688794ae834305cc48991f903410b966fd82e4943f287c0938b149ffb15e438f941e9fbb47946b044f989f24eca7dbd46d24253e8e074809c8bff3ee47d185ff1f6d0e1e1d383869f7f1b841ab43bf862e0efa7d6c2bb281223927d4cbab024e29027c0c2b509750b3e16982cf21493d9ea1783329dbb17b43098edd1ea93d6636e86d70dc636b22e9c5d327a9202640485a49ea704bc09980349bbf06f46ef45d1864617427a8c1bd2d05004607b80109a3b03dc68e493588a224d2243c4872ef93b9e1cd97149db30d9c7ac4ed781025c8276ac5f91f7d12ce2fc84b29da7131c9fb4d7b893235ea768c5af2b751cd62d887349b9f13046e74ecf8552556a4afc95f12c53b3607890309d97039cb7741b1860606c2764c53328bd3b1e0cc96c29d8b1c04ba24ec380fa3b9a0cac1d103293b062d7963a963701a458d4183873a060a75fc3232c593af61cf968e96fb12f45be4ebb873e5a3212dc25b2a913ae6a6596429c5b10f425b4e13843208740f7971a9c1f016490c4ddf81d24bda6ecc4ab2746485c4604dd3838a5c026e1c2b303ed36f62d885e09b770e741d196569b6716744344d9385c219d49bb48eb8b8221143ca4341868223ac22b844f08923a5a1a0c3411b26118c22d8ea29b2745742348e9486830d048af4d87a93244c26aec5e50c66159c6ae46fd8dfa5b526bbc6411aed361609788a89b0352241ba94550d720f526aecd5d23cd35fe3dd82a29afb05b42d24d7987421c526bbc6f908625ad26bad299029d35b62bf93889acf13bc909858d023e57026b2c43d096122762b5889c9abf1bac9da4d5da84a20926adc5e50c6a189a6acc0a709013556320822b21bd354e2e685cb23ee0f521a0c34122f5353e2e394fa9a93049c28d41a1824e06826a3c6031c8a34ba6a1c36f2a2d0db66a18b3106da2e026a1c36106ca307a6a0c5b50a4d34f602d97969a6f4dac6f44d338c7656ca697c317066534ae10786371a4f547c19a4d2588ee50843334d198df64ea268bc7a304c534561cc83ce9a230c7444047f5808a10243fa809a9a1f0844429921f2ec6180a683c2cd0dbe5b7a680c3f5023e530267cd1f702f133ce9468218969354141bd47419ece40747878fa9213a428424d96bc849309243a04983aba630ec1ff8c7092d7100c42548838982220a477c1bf03b5229e2f286f50d9d212e18b8fbc90671ba493a907084f317b4166847f1ea607bc02a82ad04f1206e2ea9392901718cca3e4809831a064c0e9859e900b00bc019956b1266108a3ffc05725f912d625d85ab092a12d23f2c69728a902f62b68833106e1fdc3cc8435018202f40ed47bf899a14cc21a975b0ad91eceb71922f25b91ec60da80530365115604184548f5709bcaae47a1880656a23cfc669284e0e123b4c10d031d1d9602980b2857f4cd4220425f8cfe0afc26b945a84933d44124825e8ec336ecb8447419ea2097c123823b1c9d1cd636891d6887700cc143828d05c210ea1e3c20f078e0cd2355c6fb0cb91a6e2fa82cc8d331efc301469385020e6c15f468fae3a1c82340c853243e3ff430146718d2e1c9a2e8d4d72742044ca04835c89d30c0c36044a18d361a6221cc4030c010fb61d181b2878f391430243bf841e23421dbc2bb05821c7c1cd9353096d0d3e25d84b707c612521a6d4c3071d) (ReplayFast.packedGroup 6 0x4ea45e652c3a02a4b0c5c98c3b186e2b1c2f285570aee30c427886f5062e084477952c389de100c9618b9f15a6317c97a92f998be179471890170c5e2d0c21c831d28f14bd62b1961301854b0e37d93a90d1f1a3c3988bd129264a3e42c88270186158c2ab50158df6316439893a9179d249e1bc8926a0271b9c9af867f0e42178c7fe83a326320ede1db8c4b1866314461f89c709da404a1dbd2f9260e13bc2019013173e317c5328c47062e1bd41db5013a5ea4cf4318831720293fc60fe92eb083a4b5cb85865725a25d4420190f122ce4034153838122990a9e2018ba1173635742e48b9483fb09a480986e70df648440fe86a30ce60a1c39086e526be3ff415383a306264c6420e930b25f24b0c947930709de100c9a78b9f17aa05cc1e18ff0a69f4cf43189014a67b1cc45e850158bca472c39886f51795404e97592d70cae5c2c20e933d25a24d3c5c98173201a404c24c9014a69f13bc201914d201a05cc99a837ea67b1074b85865725a25d442778403229a40341bf9321a6724c821bfcb9f18ce317c1bf86ef2ead4ce6396873114ce0e845eb53358e5a2e82995c2af07464c8e3968a64a643371c3905319985a4c563988bc6a51f4a3c985cc510e622f32947d2f9251e4c1e61d873117914a3e277928f0e622e7c62f8c470dea179418b83b6a51f2e0c5e8928f17954be662c92f78e622f3a97ac73117054bce6e88dc70932375a975cc2f0e5a30b296bcc5122e31cb46295167a2e2459c2c3900ca5a3316c3968c58a58729143988a64a0bb1cbc52242d98502417416c452b8836512429552bd8172244402a847ea55b0e74b588cdca55330f4b048c5aa30b169c2fd50318b8e4afa6a0c47129c125fe2d4857d0bf525f600b918492ef16a42bf85fa92df5d2461e491b8b561c82482c6a30e4d22de2f996d08d1f18ec3228c5483131ca436883992906062c0c4868e8bf7171c2ed45578cb638c2207c40f1a810d4e2ab844483c7113486941dd9fb23ab205dc1e301760772035c43121b5009e2269046802f005c1af806b004e0d4c1b1891a80d3025c151402786de005e013903112ee005c03495bd120a17ec08f96ed12de22dc27683a10b6643d44be92a112fd17ee01392a90bf6005cade8905062a40c44bb832f0f96209c78988f912dd40c62bc9030a5534aa4035c06b00d2160c0b452a986f2005a950c63728f53e7e31b949293231654717498988e212da4a1c5a70e410dde2d4939680df130421a406d8b0a1232012d4a7065d005e4a192a9002e0d7c1bb9686802f4aa41af8027255a2644954835f004e24144fe92a906be009c4a18017004a18bc95e897700da080410e94f90caa1f244c4897f0f4e0bdc8c4406da5521c441af802712864a84037806d00d619544be897f041e08ac82f96a71f3d4af6954871120614ae61d180af05814ace0e181daa553250c45892a92d0d4ab63978942a5530dac4a152a18e62262294ec2411c8125962018d5c928757bc1b789650df6250c0f989648c0317943188600a53713ec8c9528d8dca0e34b7e528ba51633943258c60a517190431b8c5a926b24d475996a922fd27ce3078660926b27cc49a8ea8a0df41bc3889078a51310542da94dea50316dc296489f913e0d127aec5f103da184a40dc81b23a9265e2a28166921b24344cb4f039e0606740cd8f5c9e07017c0cc8f029dc74ccc460490d921a067c0cc8ee2a4f32d441b08beaa4eb169c2d7850aa4e73c9c0cf903aa4e31c741eb48df812e017a03cc04f00f246d2225c44b11bd460e8b79183088e461a932cd49024e3d9a931d26317aa1cb45eb52638e5e1cc4633409d813a1392929c5630bbd491e03f92468b33166426a963c868f0d1c1a687d292c7258cbc7524b98261cc4675522f87360e3a914c2ef05ee2c3a912c4bf0936138404ed27701393c5e040807d01063c5a90cd1910a550d9e90c836706d2300290ccb6506e22c9a284c4f117d5141e284850687db16cc1f645078a0e00d290bcb81183e0e9c5e251f986d629528f5c36b17cd45e626084c5097e45e28edc39f07a547066088649183d34b62628d2ca013169cb314fcf8bd21a147284f999bd2358430a48b386ee1bfc45944af895e4d827cbc5f504fe19ea7c9cf93038a06fc0e58fce9f273e4c0de81c71f313e4e7cb8f929f5b0e6c14082bc869b0d341cb4f9d89ae5aba71dc0891c7531fe25f80f7028a4a7a636cc2918da100463f4f91a5121c32780c6332a713b7637592d693d70e641c7474193d61d026c2d009238135a60e181cd1f3908b611691b4825b04b40d748dd898a35a2406c081058a493a401c0ef01ce3c0234cd27104cd036e2d886c1096e03f406d469585de082c34c40db896e036c25843b7824e13b420188dc870b13c40b98d24855f0e8c53383a3055e2a3434a8a791ffa2a0c1cd8a43073e29549498f8110510abe8ed83a31b0a29ac7fe8a830d2a29e4276839b14860c5c38f8a670aca0abc54882b50dea12ec1fa8efd0bc62032157c3a31b0a29ac8ed880314ce2a443208ffd150610c437a869514f213b41cd8a43062e1afc341838524f2178c2f482af15290e168ed83a31b0a29ac35f8ffd15061bd434a8a7909da0e6c5218317073e29548e183b70576122c8f58269152a4b0c1c248038e3e1c7496882b10976183c360446f8aca47a4401846e9b0b)))) (q (q (ReplayFast.packedGroup 6 0x2d12347c64909de100c7808e0d2b3e156434185670e061c043478c429e03100c62e8d5d263e3112566c697159a3c04785c4f123aa30c2780c7e5166e0c7461e8c370c6617948f7869710fe215c9dc865d2bd6082c5634acd8fca100c2778acd18c22d142f2831d0dee4a2c8e54acd8fca1a5c32484ef08061a3c59f831d0de6472c2f1867923aa11c462182df0ace207ca98920502e6405c8c5468f880617943778d5d23960c748ea8b3887db312c61a892718ae315423b84ef18b617a43778f010d0651543478b3d063a21fc439873f10da20f440f866d232a1454137816d02e6047c56683ed14bd3c0623b8e510cce16ec4358fa510e60c7459e49278d2e051a1c1c3830e93314c1dbc72f17990e0e2ab8d0d124e3f04277840307062f5c5e98bd11e0218cc90783b71c190e0e78584ef08063fc423b85e70e923fbc70685bb10a2215c3418725240a219c376956d0cda0e0c43f4ff18e5e3192706c4771c19249e4938fc1987a1cbc5e449279a1a100c0fe8697124e2f5c5e88d5d23aa2f2a493c1fd0aae249c785c72f2515249e27784030d2e1cbc63091d50bca524c62488510dea5a5a347cc5b0ace4754620455783fa2e645c98b971742100c2ab8b9d1736100c6ae8633172a1c042ac455797261a5c8ea8b951aba2e6a153c72f170507f615386fb25860a9c37d9307124e07f4153868f1e16179c3008c3b08ee30dc2ab89ef0aee21ac4378c31108213c437a943f1f3f21cc2dd831d1f4a2cda300c477080613bc300862f1c62158c0618825103e21b49028ac12b26162a785c1fd054e1bec631873127522f4a493d015054d1a3e5ce8b9917262e5c5cf86450c03100c23b87492b263832153d2eb2ea207f420e82a68ab311dc20187492af63832153d70b0cae1a3c9688403054e31446318c6718be11dc6ae8e0d188e0ede34191d4854f45c47f884ef08061804153816d02e60edc2ac42a7a01a0a9c0ca8fc08d1f2e745cc8b97173e2e6c23b84030d0a38320fecf9f03fa30946168c21184e30a4277928e83fb43c47cf81fd187630d461b868f1792196ca4b948906be404a347cf0b03fb07f47cf819525ee100c3478c51189a180442c88270aae158c289948109d64f3c61f468f9f3e249c27792f7080643c47cf930b25ee100c3478f9ea5ef40547cf50f19f3e43c45c852d7ada219e27cfd2eb2ea207f432b970b032a05b420e92d108063f047cf840318a2317c15394929f3f06542018fc11fe2100c0b6860122e20a9e42c882710a24814277936f0186163428c84730a6a0734a5e96c883fb07f415384eb1f3e30b46138c29251f196c3988bc729124a8459a4f9f83fa0a9c2758f9f186a30dc7858bc90cb652249508b369f3f07f415390f109d64054201928f18be4be42b18f9f0a254a3e20190f10cb6525c1af88d4a2cf00bcad550f1973243c45c94811a66a2e7a153d2eb054e5d421bfc173012e0692153c1fd2e16195c275841d054e4b44201900d229a20441bf514d8db658f42cc9316854f07f4b858657054e13ac20e92d108061566806855906ff0dfc8a645599fe24034300872d10b2314c41381730a324ce4533811f03650a9e20e8b9917262e5c5d08b9b080635741538b9522ce58f435091d483fb15640fe8c2d0cb6525c3988379178d07f62ac81fd172630ec61a8c370cb6525c1af873117925224809cb37063a5aca0fec5592026100c87881fd18a2317c27792f683fb1564809840303fa31343008859104e155c2b191e70aee30fa0fed0130c8a07f42ac901321e2100c20e865b1c6240342b181730186209442b86010b662982878c403172e2e7c5cd928f0c01404e80a85588cef0de4a4b4559a5d607f4ba886572e161074878856125a2100c80692d7202619dc2ac50f18cae5c2c20e92d1080640344088c5120272e7c0b985b314c920468b88403201a459c153867782e60ede39685b314cd07f60fe86770dce1becaaf848d07e21b9418983b7172230b46108c27185218c42f28811158a1cc45e389838e420e8452b8211024e351a408cc2d26be4c521dbd55f091a007c01986e7102230cc5c98c3b186a30dc2f283b713053c2e3988c3a93072b1c61a87210e622f241d08a590172087c04b81731e15204623889831896314462689c70bca180442c8811094a02341db8acb012e297439896ff17990ede373935f2bfa1c847fe83b6930711c427789832026100c878930b98be4bde97c856301863e7e41288571f3d43c620184ef0aae158ca9880c302e6209440f8857240a18042c59017abea2982809d55f091a007c01886e718b2404c3988bcf159a1c841d08a5f138204d405c88dea02731649af92f6930713bc5cc8b9f1736100c31885e50c02472c42c86f7104e2c4c0618563202d19de97581fd0ac24b5cba886770cae5c2c20e84ef20262e7c6338c5f18b2260c37785e5201a43c41c191caa027195cb85841d25a2100c806855902e64c827f8c72d18c115662018ba117360a9c6ae8601172a216438095d10ab119de33a86772ea2195cb85841d09de3fc46338c5f18b2260c6ae85e50dde371c62391cb062651d27f8c6572e16107496884031b8e40348b191731fe239a486b8625173605cc99c87209fe3100c6e3933502e64cac39041fd83fa3fc437d9013258730b439893a9178d404e80986fb25864c1e628873125eb) (q (ReplayFast.packedGroup 6 0x88442f434b92f600541a58bcf17ae156452283c9024e20445e5920f1e2620a43e6927d16421c0c7d28d090b8e2f343cf870b156115665eb855907932f1c201931f179635745e8434b92f6342c1e4872f14ce25bc98f8c4909da271c51b85bb0b8e172c629879f15aa08441a583f50a32546c4128c6510ae1a5ca4d899c869716c4999847125b20d2a51bcfa518c2544c5a249c7985e4aa42768519103e20a490287cd24fe2d143818fa50ce216ec2e38c65287e314a4c1c3830e490f26685897b002a16cc2ac841d0e5e4aa496c8017073a4804b0d86d70da235bc6e296052bbe34241e483cb1b52368c0af92b48ab321841ce91990ab21b443388ed492fb3e945a2460197a618045e6497b87da498a4b9c97d270925c62e3898092db005c7f085cb01c6489c0529351096e122469e4925904e3c4a2d6c3a10b5a1c843688670916f0c1c35f480190022f1a430c5c71fc1200616f8bca8aaf179437a8ef2802b270c00a42a7aa5a2a6200ac2a71a3200520fed2a114c100562ab82a70df61b9c00a81fd0b621c8468483a52a4a1e7e00b893b0b9a27d435f86971ab24e4a347c17321f9155e15380150b724832153c68f054e2e4c61a8c3d158e08441b78317101630da153c0150c3200540fe82a70d1e20043cf85571896314c5658a5d0422049c69787cb104e3c4c61f88118b9254922abc2a7002a07f43cf868f1002204462d8ad512de08442ab481189de0a9c00a81fd0d1e20043cf881110c222dcaee83650bca3edc0938a60916f2a6c3858a2290c3005c49d8fa506e6354a408c9c106de3eda3cfc01503fa0a9c49d879e90032e645cb8ba11552200451b870b8422049c90988251052215c3e68333066a1b2c3854801924a1e7e00b83a10b721c843688d091fc2173467c47498606504a347c1fd054e196e32e84e8854f0a9c7e046299eb61c9a2fec26925cd0a9e15381fd002a18a44938d0d0bfa196c3a445fd8b624b642fe465b8b624b64347872f17a6196c558468f95aa319432dc21104de4dfc1fa91bd065602342388e2b26e64dc2314c0150b6207f415385590c3217f62fe87488c3316c496c45fd89de17f40b981272426207c902922d0b1917f682e8a668ab346a405788ad00464ba4a09935c854f0a9c5d04557a2f634ba0fec1fd07db1bec32d961686eb4a6459041fdaea25c2c931801525a220440fe8c5318ce13bc18b83ed15aa08442ab84050e520e842dd83748aaf1bb463085e51de510161e8835f08090dd6533896f02e60dd2202c211216231821f6c39f2332005c368839f132a1ca42e685cb2eb107f600a926325a220443968c5109de07f45a18fa50b760dcc1e8839f07422b4c532821102e6049c1bac58d263a34ba0fec4ef0de60d942d881fd2bba1c347c8888f0bfa4e620fec5630ace507c62341e78b9a1ca200ac1fd03ce1b9c2ab83fb002a30ac6128b911842309c2f383ed166a52241ba862f07a2524438f898315890fb62778c29062e179c31b86f72b22101200ac1e703fa155c1fd83ed18662e4c61a8c390bce1564a448fa528aa18bc2dd8683186e394436280148ab32cdc2ac84f11d3e30c22acc4770c5230da1f6c1e703fa155c1fd9561083a1a3c6c080170ab20fb462785e70df625ec20186e71676313430c86370456524c27584ed10a25b3461f885d21a2206cad880cd0cca36b485443ed880618043cf8b4129120dd490d862f0ac652441f6479f89de186462e468f98962e6462b84ef08ee1a3c2dd8c550bd218a47288e1f16791a3e7d28c55167a18a62f486288aaf079c0fe8557184a308461384ef07f630ac2f39299178e2e4459a8c29074e0c74373868f0dee18a433292e08d1f0c7437b86cf0f3e1f7c1378387158a0d440b98a568c67005c68493ae8aaf079c0fe8557186630d41fd8c39186e2e4c5e4863309e230c436284eb08ee18dc2e485e729f61a0c560886b10c2542c9c6463388ee18cc2dd858b107a1f1c74146338bce53ec3418d2502e63f8452c4629863a1bdc439932d10d6560a2abc1e703fa155c1fd85590c5231341fd85590c522f3462784030c6e3fbc7c0885a8c53100c3008c5d09de186494c8b408c33179418e86f71dfa54548e54559972e18045ce45579732312c2778c5507f6315c2f492110d06394469285bb02e63f8452f43fb8df619c21c1d311116e5ada0f3c1fd03ce30945c88c2107062f1c18b84ef184e30bc61485e50c661bbc1fd8c2b0e7e1014446868328aa2cd439387011846159c1b2870c880b21cc39f886b10a256e47a0826904de08040d88ac487f730bc61486ef184e179427786970fca2cd418e92bf0b7649749968a5708e20e8433c86d31b350e0e3978c2e83cf07f42ab81e707050fb6ad1820b15a1079e1f681e71866314c4e38c4d1aba4c7c61f41e787da2b342ac8c39187a30dc31986ef002a515459b831d1e16179c23b887310fe21ac42b866d28724ee41348ac7040206c200ac0171872179c23b896d12e625c4341869d1c1a2b041fd840510d6215443093b90c4e18a40f3861909e213dc6188015103620040658435099a57a40b98cf914b118667cf8e508ab313bc3478c6518c2179c2ac862f1e021a0c30c94552bd62d1456a831d247a50e2780c5e708ee394456085bb10d63e945a2831d0dee21ca2acc5e709de100c7f7855910a21bb4381873f063a) (ReplayFast.packedGroup 6 0x1b8438183731ef912d6397864e829b14140a641f78c5e3c7c36081f70969417634f9454a0ab1054308464f8ca6193a829c62f0c2d168e13797390b4619aa80bc5b323e1141e283859ea02b0374065830ca02708c416d82b8914b194c38388a50c7e317a327c64f17a9403693a85e0a01310e47f8cb352d353f0631f8c289f5f18fc5304f5d9efa3d741aa47058be208c412a414d8e0a05327cfc6112606184a7c1d4c905793e063708f649efb0d54118962505fe1af27b3c6170c221b8436c85f106ba5894a0286bc9267185c20889329ecb56643094f57804218bc7a9d107082a4a2430885f1166936162f78d84981b30345f68bf9181e2f7c60184ed1ca317a47284f3b8e06079a791c6bb1e46036a792c72f17a13c8e341935a9e3f00843178f0b8c021b02780c01b016920c641884d50b493bce3d880b52dfd16a63248653189d169627d85a9101204342d2459b8b361b92767c3f523cd3b1695d83549d3f01540d7452d87c254ca20bc5b509fa10e459a84170a5934e615c8d3905791ffe25887ff096d30d6620856718693a0e36080fd090138ee39791c09c1f04340c94e0d8e5e2ffa6f9cfa509ba51526e2c72f14a5309e613926e9b5b1cb43978c1084db137454d426b84d609b26d1c4ed024e3d9c28a4d8194ae1b921b8c37106d22c826bec39b296935be95c88ad1e5a017482a4d5d86ca2cfa6acc4ef2bb249ba27cc57109f1354e13481b09a9f0e8c05785b903690e0e1c18a58989b09bc6264d3980aa08720fac31f03aa074c0fa835c9a4b4d341ae4d0d8d7253ea319c6971e8a18ca685c3990e063e94a2a9735274133ee2388d7c99f319742bb96b898b722343864c57862a202a62ac6eb2d39313e31f8c54989b11dc278817328ce1642625c5cd0bb51e7e2e5879e986318bc2af401591f20052615d26f09e2309e0b995d6984b3f44393486790a2219cadc45fb8b5e17ea5e6c4fb2db92e665d08bd7074e2d125cbc181146127064e089f593ea126c24c8f1e93eb44a424f8f22938f3d9424c849f1be527067929139093a44aa4c4c2c5214925ee2e686a50e5525be0f387d28e831f4cb7f46958b9a28c20feca5706b102de2e6840707a5005600a81fd016e07761bc9694816f00540fe80b7186a30f461b836f041e202c189831513d62cdca0487032a7d02de00a81fd2f260e640ee80b71d8a17544fa40b7802a07f40ee9793073202dc2b183d3080e17342ef40b7802a07f40ee86950e160624bc98399270e0f4c32e8219060e0bfc70d840701be17342219525257e520c7179503016e0a249e2801d223225bc3a096092a6a4a2ca9c8c648e831924107874092df10746208c27138204e44e34407860e101a385c1890ba31c0ca6b8fa50ba217340c74695af260e642d9941907a60c1c60393830302101e2bb8a5f2bf5077600a81fd263e4b440ee85632d2a0d7c1b9970b1b7a158c6038383080e58245a288c5041e52b2203c567080b1cb4623438394ce159c52d41dda5a200540fe81890732101c34a969507a60dcc0ee83830e16319c5a28ad5062a1012385c72d18a21c2c56941dd8b621cd48eb82fb06021ca436b81dc92db39dc0c783272a891a562d897930732514434a86d70da21984b858ed52c0a552c4b68dda880f4b4400a81fd083a1984b8584072d2a0d7c1b9897b18ce2d144b783151ead25ee968801503fa5c2cb4a835f0e5a4e941538c2c880f0eec0cb941902f21a54259897b2cfe057c0ad916f22b2414c75b84072d5925ee76780fd13d60c3436e89048d2b05e4a0c85b32f260e64603815f270659fc0c08ecf1462172c7174383a646299a0c4c5c7031107f65cb86e703fa2f2461a80152c360e0c2d888112a4a4e5461885bb0b8e30dc5638c330bca387431b88510d2a4814046898923150e0e0fe8a590dce30d44bd8015070630e42f38b990b8e169c6a78fa5272a1a0c61b8b37158e18dcb994b9983fa00544bd8c3514b20e0c61c8c21041e2f2437d8d091866124423b8b99158e086404b82ef1e1a41d45cec0fd016d2e6600a81fd186a30845e4839b186e0dac1078b910c6e2344428972b0d9a481459b952123290e0e6108bc90abe40c41c1862f158e30dc2f280970d292e5e0fe8fc097270d7c46243838d2e0a041c194fa972318dca464017802e48625a0c0171c75141e00b8506967b005c7d74b3b802e383a59ac0171ea5201600b88049067005c41944a1802e128240dc017103504fe00b813e959b005c69c4ac5802e5b3a2a1c0170a852aa600b8cfa9537005cbbd48a9802e22a254cc0172ac928c600b8a3094bf005c9c94183802e060a52ec0172c99295e00b961e946f005c84449f5802e5752192c0170649260e00b95589267005c4994601802e27d22bbc01723ed156600b91c681c7005c0714035802e00d221cc01723210d2e34b8281130507f64bd834b03fa2f3c21c857723aa204480486970c022f1a21cc1fd179e0d2c5e584ed25322c849508bd083fb0d2c0fe85c922a907f61a585831b7a0d2c2c18e310c5e22c41af929903fa15648aa85c7087213b42778c3e887310e459a92a1185110e620181270a32209441488570f9a10e4365832e938f3df47c1853d1e7507f62ac834b2b8a4c7c52d84ed253207f4511455992f60d2cae286fb13824a6498f8b3d1882315437c84ed2a2217a43388c568793))) (q (ReplayFast.packedGroup 6 0x3bc0f043b3876624d2742c45f089a3f0a73ecfb31cf939fe8958e869b0f361c73f94a51d093a1e743913d08a644d21f9c6e107e54a069e093ef29f5217642e881ea4fb175c3904e7fa91e111c73f527b85ba1a9292ec4012b424a4a8f6c7a304cd467e31c84df1deb0ff4237449587fa10c42374017a9ba3bd420a85b52cc212ec02a80172eea02c4067849523d93d665f6856717f104c642982211fde562c56040a9826202a2789ca8b02e6334a510c6ef0de22fea400c80114425a4a607c5e32695288698f8a20962308041504adb969e15a459b4abd9eb202ccb384a2191f22af440084e90e0e2c44aa7872f164a2b6caa98a210e1a049c4478821181d2c46383954f0dd21cbc5928adb2aa62c9cb0d870d09da2cb45888e3b957e2232607cb251e262c9a58bc2e30e4d2af640084e911f21cbc5958b25263e2af45934adb964a159c593412f9dea5374958812f026622a2568d26b162d2afe2f4969694a32b6c5748af52afa2b42400c72f100249744008a51157e0c549108bd294a31cbc4008c0f233e294447c8bf1024e38ec2b3925da63e2ff291ec6c90a310a9e2b382a6981f1cbcae38c0ea45b16cca0f4c0f874620045308901181e2fc4648922d17c602bc8de93bd1b7a22b41f18d3ca45b200437984e9233e0a9a6a6c0891a99200698f8800a32349ec42d515997e62f545f2889d181143c62f484ef2a1d416e374946e9dd73bac300972f01c5200639788009ff31b743144e238e3e55ca647cc930ad230ea61ad2c726820b025e8cc8f1869105e77a9775082e5c8a400c7072a9e13a440086f311f2483c386888f1126487c4318e2317a22fa2711ce23118a29148c88a4e957b2af400a4509ac4214227e4c79f2a493a0e2f391ca9c472f248ac8bee9adb10541bb4d5da43e54225e8c8c5149520061b788008ab33a0c2ac4abd8ad254f2400c801120213a46ae84e90de6483c386888f243e16cc87a83a3062a2f44a9285c72c4222042f4952f15792f4618a84e90de6483c386888f243e2f44a978ab697a3208427688810bd22f44abe8be09abb1bcc37485b3120243d4907961b07462e1c55a82091f2120066b684e91aba1bcc286920f0e1a223c429882110024ef490f90f09003143491e8ff91001357628686f309d2047c9078d5c9adb13a492e86f31ada48b47118f958ad20052711c6f324ba35b4386888f243e24047e44d6da77a02a49078e231f2902a62d983a3037202a49de8d6d0afe416c9404f959f2a2fb292ec1312e562fb291ecbed17f22f3cabe8bde9f2b2f647ca8bc8a45b2adca3f8bf8a4471cb49928bfea437083ca8452199ffa1c828fbc2ef15ed47c632f8616a38f0bcc55b51c197e60a9c5f251918bd208acad8862b0d0610c48ea8a4aa2b317a411584310c5534462f48d109eb303341828f59057143c6878952f157543c61078f4096631cbc3968b30a13b2f6423b8bea9f932fb4a8e8ab49f8311347434faf81ee550a7c1c37307a9061e01481868f3f171c3cf4f578b524a2a696c0f91a593c7e84e8b0a900b00ac40245c38986170a056c1ed01593b9607b8ee4910703bc44142d987360b622e9c7010ba5121e2d584869bcf01fc6f3425f84be19ea0a0c4bf02811156033845491bb0b2c46e4efb81ba5a82402c01d1009354607a8d508293070c0a440ad803a02b267ed67b19f93b9626096d29d8751dc7614a99aaaa2a62608c72f0e5a304468796229c7713a438b86f31abb0c54911870c906344b489a8447227916962d2848f01be4eb44184d3788020ffc5d145098a122fa262ec5b32cfe0434b7f4389863a0e22188c2b30621313e3968e3a9853049c7894a818ace2a025b8cca30ace32fa59fc3151639260e37986ef16e106c61cf8f830361061e1cd803100362a644c1827b030e038a4dfcefb1dca26fc7e44acf8b9a1caa329c6ef0ca52b2e02c803494c316cc87a46538de21bcc5b044e98ca6298427485a92f023c7a530c65309d21bac53085af0e5e475cb354a618c7e194c5308acf159630a404b81f709d2317459f83151aba1bac3978bd10b5e43ac5cd82092a6e09bc9654acb8ca600547ab84e9914a2b2c329862f0e5e13a4b354c37824e50ca565c7090ca62b2c61b839d0b6612cc87a8c4e986f07dc56586530c7e2cfc6ae8c3714c2049c39788c517a21f2c413931f03123c4c9098cb498db0ff46364acb8e12194c2d48acb0b6643d41d08f1e9597194c8ac831506ca16a44529567004218bc7d78127118a50cc3e583f5104e185c308921326d634dc36f86d91152342402a805f237a3f04b2e809721e22b2a8acc1f70c7e2cfa89cc31d04de480a7e2c5a5273525b60e9896c87670ecc7e28e9508ba3a8a895d62b1d0a116489851298afe36f2883c6e9233143f63749016a1e3169c40449259226049c49287ca991f15a42b58c8ea1a3057c1e841f791f207da858c3a321e942a6b3781b8a1131bc437790138e5e2fea5c6c72f171937163968dc49f3f5aec97d86a109193df6a04901283ef07dc4524f678e061c127aeca3123b51c161b983548c9f015402c81b883ef193c2d48f7d20ba30c4381862f1be63e940fb87051f3e23c4915470586e61c120fbc0210c5e07dc02e841114ae0dcc7ae41f78dd218bc3088f670bde07540fb464f8b52193c7bec72f0ca659aa78fc72f2cd5193e31786130be2) (q (ReplayFast.packedGroup 6 0x158ca0a9185188643c461f47fb91f24c1c39687fb16b228cc09393a518b61c34447921f104226c262dcb590ad62d0a3fdc8f90e5a4c441b393070dd21fec6389061073e250c64d8e7919520c5465686f3045617a498f8c9309e235b4a878c5a9adb13c4440932d0fa235b2830ca77195a2baca97809704121f243dd82a104d209bc5d58f3d031227ac4bd969e9e1b15e4b3147fb86ce23e4988872d0ff64c1c37988c50f9a225c3868a81a63e323a3fdd30715261fec50d8d770ad629923fdc3150de64c1c374839f12862a1c2778a8f045617a43fd950f0d0622348ea8a8129751d163a2870c9c73049caec88c49aff35fc3e44d778de6599ca97473b8d2e5aea316cf0d20c2494471c442d845622343e7889310c618b46bb842d0e754c5e1cf90f4a62b5a942034b1d862e2c724d8c92b065e4d0c5ac44a9aade53821b3c8011bee1c1c23f89b109520d9a04ec0ed013912a62f6865f0d2e266ca2784a921e9097e1cd828104bd1a4e38f82c087ef0fdc02b86929363270c1b3880108fe3d1c140880108fe3d1c98a880104d226c48a4c69722920f8c4cd531590024c546fb87072062197a98ac80108fe104c98891498d2e45244cd4367900217b498a931706ce1a5ca4f4a6f942254bc5134367900211fc98b93150dd246641d285ed0b621054383954f06f60fd498396b70d2e0e2c4cd91d5257e11c425586530bc216ec2b1870d111e208441d8a6f023e1c1c329836694df152453685130b1629ba98bc80108fe4c54985c69720624c2a968c7070e5e1cb4931856b17e5454623f85ed2ad6479496886a322a20a1c870531590024c4638391b09a4b3494a2b530b93361afca939458a60f18bc6fb84e88b43169c2d052f998e6025c5764eb9839a3ae2968d6bb13360a1c070945883f307e445480d30461241635c92d0851b241414652f78cba1af2975c5211cb608e473a52d18202297a506ca11141e284cabe8a0ca45348a460f922925a14ba66418cd508ee33a28b6c43d25d1219e4338f4086970a048b6834aa5d354cc33e52e18bae059296fcbe7183a11dc60552d78d461a8407152918c8a3382188c055062118a69488628879311dc1e452d185e62b0a961c26914f711c497d4a6d94f629b42788a6e879327bc1e48d32a2bf457c67745318a620d1253dc4ef09da29ea95dc73116654ad63968b5897771cb45dd4d6d8a6a0d1228dc51b16ca1bd45bd451b8dee1be466340179ada005a1b8caf9012e31e21b3c72f0a12146c416888f0e1a0d9c1b48371256a150228dc8211076146c2c58beaa57305cc7f252b588622cb2954c233231a07e4b5b4e878c5e4c4c274497b81ba037c4bd4e79995a11dc6384e079cf2381c74345018a0251d2901cb8f0e622f128cdd5350a31461e00e80b09d6710c47595183992a32ac2188c3c9d2f3a5c9544f7f9efe33a28bfc67f0cf21a8c9f54f479f3e0f8c97d4eed95da31cc04b8a78962f3bb47a3805e846f2c5c11b516d8db25ada8b4d2df298d457e3988c18a2af1d9c3934905920a0a1a8a8c01f003a1a8c3508287091a19fa6cfcd9f032126c6396915113621cbc8ac51538976014c05884b1019e4fb28a8c72d0e5e2cc45c68c0914a60c7490148bd87ca22f28a5c72325ad37fe24696f91bfd140e2e485790a0515762ae8014a2935b443954c8f991e159c2b58c46a28f321466282df19513a4637886ef197538165f9856717fd2e363968b8c92e3171ca8c8970804f381422f8026993f3194617847718a531b607082368c7b3a5c64f863d18d93a2e74591491d213a2e8a38e8b08ae452a8a4c46308923a327d9c72f16453dfe5de826f160d3ade8ab8eb72292113c8a34eb78892116c8a84eb38bca189c9db860287e71b8c1f9443b8be610ec56b4c9f8c7a191c64f444b8896466c759916d089e458a225d183089645a4228915e9d67116c224917e9d3b5ddc15c4e979d2e32941fe840119053a5e1ff840118e53a46748844d22a539f630493b9080632126ffc6a10e552b5e244867e88db4b5443a446787fe100456b42418482361a230c9bf1bfd117674e845d08da11842338e968abb15747d994b71cf93abe7578e9b9d36113422f91509d5f45247458453228d382e9d3945d1335381e22f8453221506a67038e0a827304e40d48f7e9d3b117474e846308b63aca74ece9d08d245b274cc65f0c251196018842288bb3a64232845d08be3ada232ceaf08ca461a7e1d6db0d7d26fe486823d137d3a6e74684471d1d3a1621e93ef133539ce8c696db2d75385e74d8e548c3f385c74294d11c3109060f182411f8639d473c84471ce518762d791d68c37186c30e861f226d186e85c861b2189399689e912d093e3c9a4edc9db1cb6186c73250e188fe297497d50d5a1ba435422390e09d3742e422990bc81933a6c0648ea6a2df0b841434e99a2de45a42358e98a527393484f845321314a3ea55823d08be4242945c05b08454a2620e8340a46f183c1a049db8c3a276a840d07f08a6420210dc60f043544ae0749236a1f341647888297214939be87d90f9089a39ba72ccc91199632bc2b28c6483c7078c72c50578f7601a210dc21b08452d2e3968b4a9cbf0a94abc425984b2094c12390569cb3396472f49f993f23d0272cce59088e396a7e1c24703c7078c22f8453219d078e0f190da9d0f39cc2238e74926b) (ReplayFast.packedGroup 6 0x11c1da86c70de62a8c49388d10e2d0ed6141855d041e06dc3838047263e0ed400a93ef0cba426c47c8467083a343c849888f08921c32233c0150cba10742339092876b1cac2e585cd0aee4bda1d9c21118ad0a0e3839471008e0ecc70d86592aa24054bc9837d0aba0eec14182dd1aae083c8338e4f2116407416981c1076a550449a4283876617ec32c88f905050ece5cb83b28abb011c2ae856913064c7c8ef870b17760c5c3968b0519ce32045458cbf189a334a4c1c0470ad215742fd8bbb0e5a2c146738c8115162dcc104952f04de025c96545fb8732062479e9471202a063c017801b0062553454c4569808e17ec4c19455142a15a2516c5e9110d260e023855d076617eca2a931f1476260c50ac20913c30dcc7c186b92109260e5728a148bf7011c2ae83b3130627849928aab062e15a4104962f1f221f0c2b187d50bf628b453e8cbd16be44e46594569a64a2bc458193250e0e534c2bf8015278219742b4959495574c945558b19175e29c618a8a2da44200524f0c9e1263e28b45388ae517a235da572caf1124a2b924f0caab163228ec6bb856328290ece1cc931f1e7a5e4ca3882ff060e3f643958e2f07a24c5435c954d0bbe058400a93ef076616bc402455d8aba011c5a9870713c21c0c8ef8d9f0cb22eec3968b051e2608247f249e1808e2d4c2ae89e10b5e1cb40238b0516e64b646bb49e1a63e28ec3968a8b197e2494651455d8e162d4c02388f9263e1cb45b98b0516e235da141c189263e0e6439587270b9a1b744f58ead0506063c7ec803113c20f4c07f92ef0aba29bc00a4b53808e1c1c5cb4a2d945a2d4c4928b5e94e328545388a7d0ace35da51dca3b17522ebc610c56718e12e5e7a292bf0b96173467c4b8b86e65a5230ec6eb0c392d5e14082d92f2235f426b8b96968f39144ce4adb87fe005255fc20f18ad0ca6194944c94df0ecc0b0883094a315e42ed462d90a64e64a49860904162b9a283c7070e5e488c2b492628a072974283404786de011a1dec509157e305a023c503120229bc28186e92c3621842d990b10c5a4c1c95580470c2a17742f197470b762c54447888d104220ec528872f168e288428483bd2ad25a5c2c58477170929464478821243e2944397962f1715011e28185b3255629bc374961b008e1c0c79d8861216218b498383f523ca1f4cb45932f062617742f085bb0ac62c54447882110762b6c5a3c72f0a12144c1de4b15a1121c3256dd21f104254dc52849c581da4892281c8f90a0526164e28569130929d62d7900a8a070dbc3168a752c3a18b498f97470dd2011c281967320ba2b6c1188b470c5a29d498f93070e5e477c5108bf1170e2fbc2848e3b0e192b6e3168a75162a587253ac62d263e5d1c316931f260e2b6c37884ed0e1a223c410872f14e92d1e381831f073653547d293950b2a349256dc72f15b52c5623f903122912b6e6388a4a958f4c9c3968dc50e5e31c45f9450394de18b4023850323be1c1c396962324c6378c6e2872f22b22fcc5f28c09104a0ff404b84772739140e53780470e06477c684964b0a06110c1b7862d2e8e29bc31693070e5e2884284870d111e208453a8be917922ad45f88bef08624274104909494eb144c28a8127148a0ff452341f98db21b841aa8fbf028607e2539d14d0cf10096093802494df37dc02387070fca197a508c4310a4314849758e468b4b3f149cd93ab07c61692506c72d191d26c6780874091d316cc1d08ef28f9f582c7cc462d8f9e18b402383730e06515447482dd1fa217c435c861291d31c0ca2a82dd1fa21ae4b1282550c251d062d98c5d0e811fee0a585791b091f3e7c180468c5b23e4023862d2ef237cc79d8f5c8c5b011c316839923be4542316c3d106e6011e1b78046885b0e8c82d4367a83e323a023c04706ce43f44004367808e240421683670e0e011c8ff85b30dd20d441bd8e7308fe0c2c8f2956b20e23f2c028815d267e42a487080cd073a0a1a216c70706ce0dec23f8047085a5cb4985442d8bda011c34b847f0cf20f8cb2493a3299a0144b404367a1fa011e1b788f906ce4c1c3fd89b123de011c5a38a0d0c5a4e1c216462d8ac6505456d442d953a08245ab870d1f22223c58a921f10763cf40c4953702da2d443669194808f0d9c3fd9387141a26c447c804723de4c1c2168a7514e629bc508822b0bd21f2410487a710c6098c315845714b110b647c89b1008e158c2168c210ad25054634442d8ff6011c506856311f259cc11983670e0e505472c93312a5e082404b87c9230a1eec64691d9054611dc173862c863708ac783404786ce1fec9c38a0d260e23e44d891ef0e1a223c90f8a6f260e1c34447921f2a1224ac0238d77158e1c34447921f06360c5444687cf1126218c6bb820315ce2ba4474842d045617a434183452a1e18ac8ea853915c126c661b85670ad626c42b19415167130de3fd8367270e30da638c12718e130de4d89307186e31c40938a2507fa288a638cfe726921c3261bcc71111e1c3436386ef186e28ba638d21f1042352428995ed141128363fd8a0d06cd26c61b387fb1362283623f85ed0d2e504c33c83030e6e40c46ff49b18ff623e41b389b1263e4c1c379870d111e487c46288211aee4e1c50649b18e0e158c2b589b1282a0e0a4d8c5630e0e23143e189b1282a39624d8c5670ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ef2549c5b9073a536457446478c8e0dbc0128c5515252b5e2dc8ad684db5814394826d0e4d2c7626c84db0e552c665ab8fac95d3122c66e4a93804a2a4c2dc8ae915af02bcb7f8fe103a62b5c2408af50e812ba6012941b0bf22ba476a8fe10b8e172c2e68741014a038c0bc82dd0ad12ba6a0d8fe10b9a2b9405292272cfe470c244c05b0912108a572d2d70ad12b5e2dc80af2dfe16748e14a93804a240401285f9180e158c14185b30742193c10e81f103de27ac54982010bf252ec4478853243e49ac3048d3700292a7e0199444850b4b5c6be4183850a060a54ec1d31fc126c647489b10fa52a4e38385f90cb6229e10c8282804b0dbc01244a1873e1282302c3f50c09009632380248abb0b9c3604025953a0c543798a930aba20040128a9f0e5a1cbc2d8897118122b9456b84f10afe305c2f288a723961f341fa892b023e3d32572c72f0e5a2fcc638856326f92a7e549855d1b892a76549855d16612a4e2ae88010bf21a5c5724285850a2a622aec55d0c8f191c492c5f900291b0e67d93708abb009449285b50dd6475c4928025264a1a048f9855c8d031bc437986c3153d157639689250d0200942da855d0e0e17e46de85630e1a223c0988683028d24964928399004a55545498925004a287c5744a938e6a1ca42e685cb1eb9287e1cc955523321b4405b8728931b1a0c0984925924a1a044c6972b004a3f2495a8c710e5a316a4c6c9250d025cac0128fc90e5a28ca492c6812e56009449295b704220c5c7a08a1f2a0d249630c898c8d03009454e86810dd616d48eb4681953a1a041cf80250b621cd487586d70e52552c75690b30b962a8c7ec4681953a1a0401285b10e5a3f246568a9317822494638903319911a061cf85fb004a1d24408872d191e52ec340888e95eb16c48eb86d727012bae1008d52894316ac245891b0daa1b4c2cf9367293e074c9cf84a0942b178c50a4a9d804a44a454e46c384221b0a54eca9d004a2ba65748aeb0b62158ca0f933095d71cb45758c7114352ba601285b11a1e1cb444793a50e1a0d9e2b18366953b009454e871716322864574931f18e2159c57a4b198de616c4687888f148d2a76012893b05fd291e96c870c85ff54942d8869728265a942e588b705fe038a4f0c7ed253d26365048c71153900962fc80248b5300c40c74025804a16a4b6c82a704023ecc18a872f163916a62d48025131a0d945a5498d854e08045a5831510161cb464245a9854e1c1c32d8218804b1cbc2d4836f004a291c153870706f61cb46fd89e11662305c32c898c93c3200410c82010d2e1e848188f9714e6087402c805d1b1a278418a880b17de30845fd49e1964a3084593402586de291c15389e100492bc618b8b3e804b0a9c100872d04322b6c0128ca916f2464473e40258e5a202c9dc831510b2216c5ac88270f9a100c0124adb8e0e196a523ca470c8e0052523c8f9054e080456d8365148d2b6e1538201148e54243e4885715b61822523ca270806182442c931f104e0b7c5144a21904e0b7a4f0c61d04310a9e3978a4706de07dc57889e1008e0a9c5108a4c94e71b7c5394a4795e2011c15389e127fe20043838a471b5a2cac526903111f22fb42848bcf0c7a38e2523c04715e20a9c4f08a4d27fe288647c8bed1eb231c250ac47104d219fa4f0c72f264a2bc402382a7149a2854274836f17da27845e74a1595e2011c1538dad0f431a5c8ea42a786de0a9a319cf3b25ae515228cc4030a310a9e47c82a68b4b15fc2d242a7854e2c640fb8af1008e1cbc5238a1517b1145e3818f3b0c650a9e47c8b190e062bc43978fa528aa16ec3418b530ce207dc98f91df0a1228845af82a717de2fc428b8bea854f049c15387a117f92d7e52482a714952d4e396872f03ee4e9496891c096330dbc58c4b1d90162f8258cc64915e2011c383837b041e19748424b038c5e157c2744af186de0a0a572c707028d2b6e2fc8ada95bb07ec7fc4ad78e5e488a556c363243517ce1b0921a829b00c40a644fd8be62b5a207c4fd081d2aae1c597349547031c7ae488b81ee222a0a0c3dd028106c618181b09503342ca6b4a3b838a491a385c36f23d5119ebb28dc2850728ec23380470b520a0c383870b2836301c2bf8a7d002a198420e8a9b09b629ba53ec5cd1fc128ee23380470b520a0c385817905ba0c3407e89838742301c868967e8e17011c2d482830ad30e8439386d11b35119e02385a90506506c1d080b71fc10a0e23388f105051576107972b163a2342233c28308ce1c2c2ae872d041e1874340888f29764c7c2b4831724d6202c3e58827228d1a06107921f0d0249ac90d8a1e8abb119c141839f0e0e011ca3885fb05f6157432c8fd10d4a1c8c26d94d30bbe005420e8a6e8e17119c14180470e161cb45dd89831515285600a89e18ad631c24c1c61d19464c7c4928cbe92d728c41e9470b873e51c498f81890aba1a0c2fd872d19022dcc65f8cd319ce5e0c2f48ce28bf70a047738e2e8abb5e4c6be872b12f6172c518446785061c1c023865a876b1c1c32e428385060ed43858466876b0a0c2ae820f13c25152141c283076a119e023855d041e1cb49d284670b5e4c942fd8d0f111e4b64a5d45fb955a2bdc7ca8f9088cf1574396820f08ce343c4478a81297515a65d985671755119e56e8aad12d62baa1dac7070aba) (ReplayFast.packedGroup 6 0x2d340c88173016627d47ff42399ffa2d945bd8b45086219041cf837b2a9e44d4244865f0cba2d3467c85ef20fe33ec11e82391d024d0487d45ef9ffa2d945bd8431073e553c1bd8641226a33e448f8c5b0c2a449c2f783fd16b62cd47114cf9856e183c7909127093e44c2244cb7b168a19047fe8b6508620e7c1bd954f226a197432f871f19f20ac46fd860f21f642e424482431d0133e65a28ffd16ca0e7c1bd954f0e3e2dec2188cf91a1710f458584b099f341fc67c8cfb90ba42e267cc23d04723a0487d9341091126362d886c10d7e18bc4c64ce79a665cc44954cbd893e46cc3484c69897e126444c4bcf8ee61fdc29e84cd1f8e1eb253ac03f00ea5d2c077902494c3459c8e6499da2aa48442e692d68ff71fec8e38bfe91fb0384951485d9c363f0a387c22b142d119600d8464857f11741a0870f057d1a3e5328c5f16862e7c3478c508ff70bdc8fb46ffadb648422fbc06100ce3a02237d3c127de1c92126c3230bed0536017801b043d04b6096814d25320dbcbc6414d825a0534bbc808729ae021400c808900560d7c12689d12762085ca0d893b008e269449f8a0111b223f404b826f04123c22126c12d029a5de406a80d303f31a94a2a414d825a09341b789e70dfe4ea20a5cc790aca30ba096d299179e04b40a583a3049a298452e414b849a4a645e78a5d06be07e42bc814b0ff629d40a68f9902cd07e694c8bcf197a267432081f9179e4a6447c8cdd197a5dac37a899d086204b43818f3b1a12145c3008d430d7e17a47e486830e16189c42e957c83f32f3c94c88f919ba32f44ce976b0862093452e812d06be32a432f863903f259e41fa870318d211bc3854a5d86de29720fcc6170c2208540fc4ce38dd246a266ec36f207133261b795e2997b0dbc656c36b183132a61b795da962f2c5c4658447191b3c0c7eb8f031de23d2a642d6252421320658b88a10892232a064c0c91d6131a62088969083231a2293c52708262cd2634c03502860d5a064c0c908a6117c8b04c5b8be2084c30a44398dbe490c21c4c3798c21594655451d8e061ba4305851c984336b4b9e4bcf86be35140964bc18b5e15fc80484390826149a554cf3b1be615dc7c1412d86de30dc61085b325324aac4809633207204b43858aa91fc221843f2899d0b76578c6a1957d240e50fa554cc372532576c6108901207204b42d992ab2c661cc45e78c18825b30dc61085b325564a64b19890120723cec09686e92a56270c08d899d2bc6350c0558565178241747f08649045e2aa25e0cbc12bb6197c62d83f50c22185c9b588a898b7030c4128731240621b43d58c1898434c7c3818c37025a1ba41af8c21276241745e091f92c6623e481c89c3047e2d4c1d291070e161f9462d899d095355f41fe84a898b70dac96f4c21986e04b494c835f184247e45e0870b012e576c914830b133a197c26f8f19223a2444a77905298434a6438191070cbe0e947a991df16a651541718c2098af4a6c3b4969a986f4a64096835f0e063cec98f91df28aa3e0c20382dd11f23086374823f0cbe09547b28354815b5b840568230917b02c400d8055126504b60968219049a0d7c38191df2d2a50646cf9299160e19747ab8cd5177a2a3410492b8825b093494c8a5c8237270ca9587030dd218cc2f6843b014a02ac9138a57117a1b9408d812c979f2f5c5f38431233d2ea69e0843d08820fac2cf446f89be11ba5abcc61198e32acabe8c8694bb0dac609499d86de0dac5eb48098b56122c40441fd809e055c0fe423f8462459c11f49698822106452b451d883614742098d80921b297425b424da5320dbc2fc824d010e006401480851cc2083c1b589692836236448688f9026909361268d790b664aac94c976b0bf200541b7820f120240e47ab925c849b17e400a929906de0d7c5e791f9133a093447c85172072350c7ab931f16e25daa126c99d06be0dbc94c8bcf0bf20054b85824d2072049c200820f184109361af836f25322f3caed873106be0dbc94c8bcf264a5dac4bb95e309e216bc2bf85db0b76576c2fc970b002a083c126870b07fe137c304833d10a22ea45ab424d8dd60a448cc91bb049a30624cec35f06de4a645e785f9002a083c5e088f92072049c20094bf1eae26725e7c5f9002a3cec6f98d4507a2515498f8219041e1c7c7c1931505ba355c2a188f92e16198472780fd21422f3c2298e2d21352fc61858bf0984352fc3044bf1ae16198483d430d832e5c2c3309551061a40745e78d5701ca029405d84971c9e3c3c3cb80392e992f3e74b841d21252f061b58ac297772a540938cae8aaf32ac0938a9084b3465cb3d425395da049c50e424d862e155a11dc23b04b24a7471f423b849a08ec1298e52975708445d54baf90a6569a5d5c6351d6518b6200862c975305ccac24b978e6233ba5bcc5652b2d2dc627685652a7518b621886f523ce47f441285bb10c618b43924b5f863e2d2c1cd954b18492d5e5c78b4b18392d4e3818e2896970c7c9c04b3f8b6a12c2340cc790862321a324c0a5090118b63418d5a8c3310c484d4489a58e12ea195c089204502a62fc87070c8e20044938619004a0cac05783a30c8e20042fc80a909110cae6de80250bf2005438386610c9215e419583f50afe1a04386862d111d12262dc91c3097612249a8432b865610f45374ae982be)) (q (ReplayFast.packedGroup 6 0x339460d82a30f721f1ca84926b04162e2c5df4303aa563b5467241b582f250642d983a10366047c0da808d06be0b9c3d88303161208245ca47b182f250642d983a10366047c0da80fd011a1ec41af82e716e62c2405a910719ca08445cacd7f06692dce0bc85b3074206d415990b119ca5c2c32c820f1b2a405a5a1c0ef24652ce6bbf865c9627183c20e499da5120052236cbc717922674522445d88da1172569c2e327f52b263a78eca94cb28d40938b5a94b7082456f49db803200a446c89a5137604d44cec1270271262e89e93e72276271479349878b3a5b424bfc19d0082041c03f8067099e0b2c06287630ef21d5c0bd809b0b0a125c246497981024c22492cb810c8e2dca47ec19b1e4d227e10c87091b291f1632782168e13083c2194581a02a0f4a219c209160d101639681dc87df0e84b3b436784be04b41b783ee84bf0d7c45841dd84be29940ee80150dd2405c93143458dd20e848d181790622260a12fc4050b5e10cc375834503ba319c992826324c60d9c3e187cd240a225ca5d8563230a534c62885bb09e216340b9825e86cf07741a28c67032e0d9c9318405054e0804a74832d24d62d0c1898b9f1e76477c62b8eac88670774633819706ce0a9c10081f7168653a43e4880f002a18bc274931307ea17b420286eb185a16bc93191d721d62b4c6a0917e880b30ec0ee8c67032e0d9c1538201068a049c19a87cb104e30a498f826286cf10cc2d8836703ba319c2198c3b124a316431781f7260e10142744433924a31640ee8c67082a3a1c4928c59032e16d4374834503ba319c9d29263086643ac00b8b9f023e4b648514433882a4c4c0ee865e880b4c4c5a1820107ea0c54384926486cf0d140ee8c6718760d9c63843f7a42a49ba1a2c1dd18ce04b41b28b4284bf43ac5cf42578bda53d4140847f04be0b341fb4203862a08ac44f952e83bb10145cf820303ba2f5211bc22b0c7d080e1018ad325320d12101d2990df600544bc9679046e317c7188563292e160461d8b4306c20eec18a8405173e2d24131928102b2057c0b0820304ae368ca7a8a6484af080412b8df711ca276c47e927a840708ac18a898b130e1f1486f8fb11ee6398c813832d0866041409480ef00ea080c9e64979880a2e7c2c08c3b25322d0c1b086fb0c5e317c3e288c52bfa29923e2c39b002a1f2443187271aae1a0c8318c628b034a645a18405173e1604718862f18be08ac31f8ad30d1f0e6c6af46778736355c612463f86c254bc1779736880b1bec20293a917a9101694c8b4306fa0d841a28ad318be57f476c8a650d1e1f444bf921f122630ea1a2cb430df654bc10482ef2c2e1f2431787a72312317a131c345188e098c59c872d253231221a2cb131796098c59c94550d062e6c62187e5188a17a41a294912d2a2b24b348b94868b2c4c5e5826306e62ce2131c67718922494620840515922ea45ca8c430dee0c545cd8b1317961ba411582092a5e18fc3e287c90f963e441a287a70f22158c09b8263202e01c452d8dbd230a05946118c3f023e0dfa33bc925188225e46238b131796195433b4979880a2b245cd8d49188510164bc8c491a8610124bccb13179656bc68a897901962a8a4bcc979133934565898bcb23b60c0c6ad4ba996262f2c4928c41073234dc6a98ac91aae356c68a8ba91a6e10126adcc4716262f2c17d8c250e5a1bec6244d57a9ea17ea6a9cc43173634dc6238d498c760bcc11597372a5d34de5898bcb0732310c5cd8d370c5e08ac6a18ac92a5e1f243d396311a8b0b9c1e94d4396264e1c5e54d3796262f2c9c3892518822c4c5e58b9b188625e4564822b2a5e1f243d3947105ce0c1cb18863f189253948aa855f14be074c79e4b13924a3104589872f1892348632a89fc99f70bbc59a4cf985e62cd25d4c37918912e6e096836316712cd61048e2496271cc46234a23a526392c234844f1c8d1766720907308ae41e2216d6f90bb110ae09683ef86c62d12109c215042600d2152c12d2a9d0896112873b07de4afca0982a52456171cb6843ef844a17b495f84d50c2a171ca2c4229a36e1afa112cb3507c60fc411285c72b1d089630a86111752084c59a83ef00623e9439587292a06135c7ad86b90dda1c04248842d044a2304924971b01963482112c6110caa4e1caa7837b1002540c9d382251b0e2e62112c6150c2237eca8182010caa18bc1ec93a70d4e3abc2158cf9044a090c1238c611736310c88191090a663e42112c061040233e41148243044a08ac1239101220a440c5118b13007e13040798de724cd33e603090ad2192432c8538081058a222c8104b35966a123a5d4d22b2cb62cd6abf8f4288574e9c74680670066184430a86a71d263e94395869f2a0610ac7ad86b91cae3a3c7578e671ce20b1c040888b1c652c6608583e516752b961078209157508ee11d8fca923f47749b2936890c3191c4004609a772269c30445ef99b608ac5b7430d87362c642fd420b9fc22b5c5538901074216e41dd891f0bde1c848838b750416173417f821915ca2e0417980cd061a360a2f7c5b907424c0448f85ef014a172c2e6872701c60b740bc45ef90c22b5c1d085b9036a074c3a091071daa2dd2244c12702e634bc98e936e84730e6c58f839f06f6553c1578ffd07461c7c11c843d08862c2c5d484410962033c06f8b6f003e) (q (ReplayFast.packedGroup 6 0x32ac2ab8173034249b43ec87dd10461e44420967d034a12749b741a180be0964374839f1286336c2778297152205cc0488b7b077627c417a83b1075e4c7c66383d106be24ac0d08c270f9616f43c8912b03490a5e87e8259852e0964672809116f63154181885b0f9a2ab214bc05f0e920a5a12cc29700be1d2454882cd0aae096466d8cab052e02445bd8ce502e65c2c1b1820f1a8e122450a92e6859b187402f425980be0e7c12c971f19550966672805f052e27dc16684a1190e14340488b7b063a16b412c430399ca017c56b970b041e1822166c50d19ca33bc14b809116f625c44d3836311a909661078258852f33940488ced052e32ac1818455090e1bb428d838901223394676829719560c0c1668455090e146c66d84771022321a22ac4ef08aa336a243ccef0bce5a5c4288e2688ab13b466387010713173c394430399ca33b414b8cab060621ac0488b7b063a339402f8c6108021974a4895eb06be1a0cae58aeb2b710b366728ced00be0b34677830310d62b04341865d2bd50c0e3e38091155a2dea166c29719563394676830319b60b34676886b15821a0c2e3872a860733b427782cd107a16442c581730b763f8454842cd90aa4594630429799ca33b42f3809116f60c7402f839f052e33bc76e8c8712ee336c9928cc70a365e0c27886a906063a0a14bd38700bd06d6179952f041235fa0b8c81b0d2e22da02fc1b51522017c6728c1b052e33b40b88cab0f62546a0b8c29719da017c6728b0901222dec18a81b50b5e0b346308455198e0e2466d817103122efa22acfe31a0213e21c4c5e70df213c4ae1944310d618bc7918760859b017c672829719da179c60d8b09036a2a446438097059a336c23b94f306070ffc63042cd836a0a5c0c485a4852f06d40488b7b062a017c6728c1b059a0a5c64342cd91f2017c6728c1b01222dec18a81b51956155c19987cb104e25c44088cdb198e30dc909429791f2096624b8cab0aae269c199820ba97e1f2c30381b9904e48f202fc1b515222c24374820b19da17b40dc839921d6441c2d78c87257a155c04b805f1f320c9c0868eac8373082c67685ed0372336c98f8cc709e206d4548809116f62c245df8173052e321c95e8097059a534c2dd858d04b220f2166ccdb15222efc0b984f11956155c9c7805f0f1a1e247078f991046481408592130b1a14d476d4297836a082c676931f198e02445bd836308a909e614b938e841706e466d809116f606d45488b0904162efc0b9838904b21f62105cb09263e331c0da8a910372336c374809116f627c417a839921d6441c2d78c871956155c04b8477095254bc10487c90f861f2c3dd880f240a1e4415182a1094650fc0d382c505e6222a0dcc5a71e1a25dc655809116f60c5458481b51522331c61b82091b4506d6584827904161f0c3ea81b5152606e20dacb0919da0c0c0da8bbe841702445bd8315041509e660390fd2b8e331c4808cab19ca321c0488b7b1612158ca4088290f9a54ba12cc7c72a5d05c6584826f062a13ec2f38c1b19421f6443586c3071102466bc8171025a2e2c5df809111e22c245488c87012e49bc3e58791034a477c0b98cda82e304b45c588f106e62a4408f85572dda5a6c92882591dd102465c58bbf15220b3466d817302e23394048812d041e4b9c13484fd04f10b36166839f02e202445c584872dbe20249a3802f00360c8c25c86d3123512e62438981073e527c391835d043a3df2243c5ab0daa475a166cb8b177e05c46728091152204b421d8c1b04f209a473492e702da05cc66d96df0db61b8c382427981222e2c13c8cdb0d36341c166848b268e1b8436c867d2c4a0d7213ccb8b177e04b493587c3240a0244548817304f219fc238858f0b763e9213cc12d17162efc548817324d61f0c90287cd062e02442f186e106e627a4b428cc722da4d1c2788ffb0b1a14ec367417181222a445c58bbf025a27dc37485ed02e21154663855b090e11fc13c82010426336c27e81730bf9121e09689f707ea10542088cab0aae20cc6ac8cda88ab2a4422a83f5082a32ac61b833a88ab2a4423f82790402336c935817309e21f0c9739205079f09a453d859082e32e2c048843b16122a445df812d13ee08240b8871f079e09a4a0492e702da05cc66d82792dbe25a436d8704879f04b4584962f0f86481410485ed13ee4bec166847119b605cc2448591195613ac27883ce82e304b45c58bbf161258bc3e19205041210ec2f689f702e209a497d82cd08e2336c0b984890b2232ac27584f10b6a0f3e29592b1198e4dac59e4171825a2e2c5df82090dd24b9c0b9891b19b502461e7871f17162efc67688f1161209bc5488e1f172a04b459a82092c5e59a417482f125ce1f243e185e70bd605b40b9816f02e21eec43687d519ca336c150866b090e168c0468091033a11c488784b908aa4d9c20c94531ee90f3e4788b0919da0dcc5c58bbf025a0f3c1738b34972b2e5467783731716524414587670d7d2e5635394550e060b846124b739e6e19a2105c209065a54bc096820a836b5ce40b681b495272b5c1d0910719ca306c08f8a9308763b7465585b30e423184945840104323622549c3a1220e339460d8edd19562e2c5498b7b19b60c5419987cb104e59f43d8c40118c106e6a0c835f02f20b9c2d983a103724ef40468b09220e) (ReplayFast.packedGroup 6 0x3f48558d2d218a130c07284e1092e50ec27386a7203e070c07d8e55019e032c6cc84350a5e14f47d58df5214a3b5c42485c10b0a58f424686e500621c0c0a74111a03e03ec72a90bd0712039427f80fd017f1404855400da18200341d890bb07d202fc78880fb01fa42ac16582c5218a42947ce80a71b2608ea05fd0c1001a0ec485d90bd09860e2405f87590ebe1d3c40e84fd215603fc22a40bfa18200341d890bb07d2031c05f8e5501fe42ac80f82cb058a43148528f9d0cea125c8ee8fd31e5e16ac82c8f69022207bc56540bf876242ec05f90bd09860e24072852b0e961d4c422881d09c2125c3be45358b0a1702295c3891d950ec685e84c307120ec440b874f0a0242ac07e80ff08aa3c42280c2c921690ec61c490bd01ca138424d84991e2242dc07e90ab05960ec2006d0bd2182130c1c4800d1e2203ec07e8e552156140469684fd218a42ec96a8c69216d140672a901f217a0e2407284fe89fb0e2485e80e509c2125c27e44ff80c2205c409874f0292000c03a44fd8ac20e2485e8d991a5a4314a1d85010879003685e90c109860e2407280cf00fa00347d58063039a213c3b58813109a138424b849f093642dc85d85610b0a16fc2979364801b003480f43b1a5aa4312006c07d217a43042618389019a0ec429784fd0fda05240308001001a395407f90ab087a42ec24d89c508f60a4414c82950cc641649bb90a489fb0e2485e80e51026138424d84fb887a42ea1d8d0c1038601f485e84c30712039427d884f2b92204c2c284e1092e126c1d844fb87121f9c4ba44b99ed2114624390ba871342f41c490bf08b642dc22790b9019e46aa1d8c56121750e2622890bd019e0e2496a93ef0a5e15141d893a7218203ec4fa8f11203e12843aa88450b850e2622880cf218a12e41c444f9833e48c45b144b9a17a1314072845f1caa03fc07d90ab1e22407c358849f2c221282228d0bd1c2e42e42238451216e0f2e86180ff2156019c85e84c1203e03ec788807d07961d546a890b48953055c7d5429387c63e742478421214a198c307829320b10f2e02884a1092e126c85d83e30796107c2918f6889433cbc0ae8f6887970f2c06b860f20b1122644d90a4890f065c0cd8fe9021a37ba242d2b7216911567658e548797108469e84971e5e3da21d8ce55217a385c22f8389a35642da19dc8130f2a03c40f082f711910c0e2b3856b04c50b663988ccc859b0b34416921d052d0b364108513195e2d6c6888bac852f325419d8bb4834f144c3968a768313062434292168343121425b41938382071c7e64189900230745bf83a71785060648987c3240a1f549b792c326f1024627781272a21017e0c9809100be23e42ab405f9612082402f8c19031232ac58480911522060419a87c90f961eec3c881a12252321a0d0c09700d20f2c0d3418980be30645848091152206040c483350f921f2c3dd882703420f2c03482a3190e023498f8dbd237a331c2b18ece834302445488181066a1f2c41387911e52069c643808d0b6246f48c083f50ac659f4a9185c719b506261048b088123017c0c48bbf073a16cc60c873119de43d467280911612084410c865d1eae365439041898312064e02f8c1901222e5a0c4c05f18322e5c0c0818919ca306c93587c90f76215c584805f183233ecadf8ced04d25adc2f18c310c05062658483170302017c60c818919f654dc67687c30d2e1cec3ea8269231e064a0c4c05f22bd02460d0839b012216c43cf90ec81230a5c5bd80910d2e33b40d0839b1abe32ac0c08c8703121ca436e86d107220d444a1816d1522336cab6931d118906260c48c8701221a5c676869d00be30644fb85c70b9a336c248860108ee0f0c1e2902e852f024434b8ced03420e6c34191df28c23e949df8cdb02da16ec3cf8269233a321a0d0c0910312017c60c89f7177e0e9c5bd91df0d2e1a7c34e8fa51e76336c676879f0c0228dc64384911522064423b817307863fd20c9d45516f506260488189034232ac37585af272a2efc5488181052e1f0c937811f1fc6331c9f7857f12325a6c66d84eb09fe05cc0c9926d200a401c3ee853323c10a5e3ea926d02da05cc5e68cda834331840c48a9101220604286812703422efc14b86e91b4e34fc807815b02be4a2ca2e8e8a852f0e6c09381811286466466d8c8709de0ff471c967d16f6207c5a59461240a562467641a1824e14340c089130f861f2c3ea882724da05b40b98cdb1bd6331c61b94e683130e8c2d990f5031231841a886eb004636fc6b7841d0c7a36e20c4cce50746024463081a1190e0ffc6cd972d0311068635c83a31dba35ba0c4c41d1b71024604886be8303017c656409193ee57ec567860080bf017c9c3818103422efc02f839f0b621cd40489107272a1f246728af50dae21b4676838f0bce09a45b94181830206845df805f190e0a1467680910f8648140c4931f19b6331c23b84f12aad02460c08a9100be0e7c0488b7b11f20f445c98caa850b0b64773915a8303017c0c0825985f6476a0c0c1a1177e017c12c80df0302515cbc886dd05021a94393425984b206845df805f13ee2a6c0678285184a1b44b01870128a2336c66384f12aae20f4411972d16ad09660d08bbf00be11c416c92ad19da336c23b88ad190d068602f82590dd20e7c14b8a91220e250c30e8c8719b6)))) (q (q (ReplayFast.packedGroup 6 0x42472a974b0e961d443a987f70ee61e6c40e8dcf2172154c7d58dd3216a3fa40e58119203e406463481971ec642ea084c003216e14bc1c490bd01ca03fc07d810921563c4480f90b900fa127c2a28553217e3eac03181bf09f223747b490c5009a04f43ac875b0eee20dc3cd8dd30ada23bc7f4850d032e446209ec00d0dba42f46cc8fa7259a065c0cd8291052a3fa48528aab0ed9042600190b701f63c4402290bd093e14bc6e787f9100e1d5c2504003a17a000c26092db2171030694690a4817f39541c48ecb049e3c42001d01f216a02fc72a80ff07aa02fc72a80ff21560f0416481c100063c441c4807d128244aa05fc1c100063c4403e852f001a0e24072806100725aacbaf874b0ea21dcc427879b059e0eb46ef9019027a3fa40cb8fab071a4d1a001c389217a039407d80fd1caa42ac80f83c1038202fc85f96ab00060cea05fc5450a7642e2006c389217a039400681091caa077c78880fd2156407c06090b7017e0b2c12d835b2ebd0b2e6cc84c5098212fc86290b9217615342a884ab288d096e05f852f018242dc80f81091caa003485e80c71b3200ec01e8f6920b2096c86282cb2172220c7d585550a9e2c62165c0c125aa42da12dc0050012000c05f852f03be3c4480f90bd01fa42ac0068389059634b445188171f5649342a98435217102fe85e825b217213040ef8f11017e42fc0848e55203e03f4855838908a25d7c00190b5067701840e08d51067511460ef8f11203e03f485580e506b71d443cd835b2169096e06090b7019e4d92060c1091caa077c788901f217a03f4855838904b629d43a887530f36207463490bb09fa030449a821b878242d20efd01f0212395401c800d071242f4baf874d0ea21d4c3ab879b103a377c7f481df216e086c24b849b0ab5086e1c490bd01ca032c797809b09c23da425f845083bf042472a803907125d7c3a9881d0e9a1d5c85e800d0196127c7d38c691e5e12e20bdc4871ed104260068389217a039406580fb1e22407c08490b7093e05ec0cb819f03363da47f484870ed242ec2c284bf13c21ad20bdc0fb1e2242f408490b7093e407c1c480e51f4e1d6c3af879b103a138406096e28213042485c92db0019042607d8f1100fa407c07f90ab017e42fc00690bd01ca086c85b8557092e126c85d83e32df2261c2c28fe9033606f40ef8ec702f63da4084852a83bf130403387870ef21dfc40e80c50f2a347417681de8aaf42f4260901f01f63c4405f90bf001a0e247728817102a493440387571e5e3da42508009086a14dc295c1511f55128607d8f11203e3cbc7b480e50196026c2ab8197033616141e5c7691fd1086e80f80fb1e2242f424f8ee5102e49343f996c726aa3eac0a88f68817f02fc85c821b1e22168c1e590b700ce42f4260849f216a407c07f90ab00fa35443aa84a08797168c80f80ff2156086c788807d217a02fc85c84c100ce003407280cf00a20f2c24b849b21760f8cb7c8987083e16147f48523037a3da4763897f0ef24314062852b13110f2e2d180ff2156086c78890bd017e42e4260838901ca169482c8fd30ebe207427186b3079516962d180ff21560e2485e80150c1e430c35986c103b9168e00680bf2172086c80f85359e22395485e84c1071203941d88799102e14d485b84e11bbe125c24d856b9fd2156eb7d90ba8aaf03940658f2f01363b4c25c45358982127c270421b817e0e2407280fb01fa3954855825b216e015c29a823b00ea097401d90c31ed2148c58980a7043514d629a874a8a7714bc2a388831f5514d605f901f01fa42ac85e90b90982019c1c48293a16a0f046a883d51289096e80f80fd215603ec72a90bd21721304033838901ca033c066803f00ea1d2c3a9874f0fda207412d86a70d62431435290b50cc607046a58d7b214a19d485d425ba17a13041c480e509cd093e07e8e7a822342ec25f84e0817f4f0c006d0c1001a42e40888f11203e093c03e8067217a130c1c480e5019e070c05f888b0292493c3b188130762495c2708e55092e126c24f80ff217642dc85580510d660a4c86140bf84b6395407f80be8a57125c24f8f9d07c642da12dc1c3217a130c1c480e5019e0ec440b884709c2125c24d849f217642dc29a9458849f42f4261838901ca431412790ab01fe395412d90bb093614ec270425ba18a093c85580ff1caa407c0338389217a096c29588910a770ec440b452b849e42ac80f81c301fe395485e84c3071203940678689197a42dc1d88817108e13842e0849708ab1614a2c43b187122b2212dce55203e01f485e838902921d2c765424f80fa019c85e838905961ac4445901e8223003485c806721820e2485e80fd2156407c08890bb0106093c86282cb0d62222a127d0bb07be407c07e90ab01f6395403390bd21820e24341824f076242da127c03f18d2126440b881518fe096c12787f3100e0b1420588671af50ec685d8083203e03f48558067217a0e2406780cd07624294162888b0d4e1a9497d80148763015c07e80fb04760ab444d860f1cf5044680f81c301fa42ac03390bd09860e2407281110e961d4c3a787f7103a20341d884e11a5a42941ec84971f3a4312088d01f038603f48558067217a130c1c480e50222139c69686a7218a37d4852880d08aa49341d84455a03e03ec72a838900125d7a1d8c389217a) (q (ReplayFast.packedGroup 6 0x3047d5810b217a04249dd81511caa039c68d8f10818304dc07d80c11ca903ee029813c807f00fcbaf40f380a6043407d90b9026a03cc85d85930bbd04d607d90b900a642fc22790bc81f704342d8852507c22dda079c05b000e04342578f1100a642fc26383df01e639540a88fab0a6e407c21a81bf01d21ff45b591d10f3634a470a83ad216903ce263805b000e04342578f111d961d4c40e90bd01e603ec0bd84e081cf014c85f84691d961d4c40e87510f36039c02d84e1098612fc86090bb1ec6077c7f4410d80a61782081d33f1ca903ee02d90bd000e1d9402990bf01e611a40884053826a014c07d90b70a460f845bb85b12f0903ee85e813502ba39540e584c3097e4304b9390ba80a742f4003805b0eca16c409a80530ae2148c6b24053800e016c3b285b1026a057472a8053216e12c40e584c32e4e4302029c00700b61d9424b8053026a0f846b08423005e040c085810d1f5603ec7f44135800e016c0ae8e55217242f470b84c101e6072c85b852303f6125c27088170e9e04d476597051e2241648b585b10c1e0adc971865c83f7072c85b80f300b6001c9b08b771e220f8c76590bb0ea6126ca4541cb80b60424ba592951131016e02d8f11035a36646cd4111892e12ac088405b832e072c85b805b1caa407c85e81fb0073039c76580390ea243043cd92b283f716cc2f08fe125e2385a0f8d0bd1caa11a470b854b217d016e0e5805b216d072e0e580e9203d077e6ef901e8397407c02281970396026c3ad879b017e076a0e5c49f2179071676580e72635066e5fd863717f106363ca82eb03c105f616180e282f7126c788413b8fee1dcc21a8013027500e607b80391d961d343a887570f36026c9e98ddf092e15aa0b4c1c301ee205c40c84ff0e9e1e6c7659705126a3c44175905924b242aa09fd3571ba504f60388168826b430c2148e55249a1d3c76580751e22002473d824910fa186c16e84668213001c24b849f0eca3c4202dc05b000e46d207dc1c507c24e9c220843f221e4b5470590bb0a5e038425e90c11ba6161c3ba923f100e05f423e837d051e26da060c007261d010e07691210135003624f87f4800f001c78880fb1caa03f485580012182407c85e838901ca010c852800d055a08ea021c0610386130c04082c51dae222c3cd82f703c100360038f1101f6395403080fd21560004860901f038642f4261800d0dc21b7437180e5019a36649468fe9216a01fc70040078002430480f81c3217a130c1c480e50086138440c879b03b603047b4901f000e032c0cb819b0795010e85e849f008642da060d0bd0002430480f84c307120394020819f018242dc02195e10135010e00390bd019e125c24d94592175001e0068585000e000437185a0800f010c0cb90bd00024304261800d019604640c690b5071a073c85280071e2203ec07e8e552156407c76b83c10f3624d2003c00d0086065c85a8119019606341c690a5000243040e790bd0986039400390ab01fe395403083b11a95001e85a80012182073c072901f000e4b12021c043203d030624f95e11f4d010e00090c1038603940ed8007800243040e190bd098623aa001c8450b8100061c480e5203e02fc00090b70006395453a87510f36076c00090b70712000c72a8a750ea21e6c80f80bf01ca001c78880fd2156086c0f04007800242dc1c480031caa29d43a587ed000e407c00690bd0196066c09e8fe9217604640c785850d69000e0038001203e003406580fb1e22000c0cd819f1fd23da408c818f009a04d40ae93aa800f000485b901f071242f400380ff01f642ac788849f244e42d41ea83c1178d001e0cb8001216e407c05f838901ca39541f38a748007000485b901f017e42f407280ff01f642ac7888fa70eb61e6c2424001a03e0e2485e80e50006395407f80fb00a242ac7888001217e4bc485c80670982001c021815d1ed206bc02080c101320a4c3aa4043a03e000c72a805101f63c4400090bf000e03fc1c490ab203e42d41ea92a4800f065c0cd819f1fd23da429191188003000c72a80fb1e2203fc855800d203e02fc1c490bd01ca032c0218197033604f47f490bb0182256c25f89c506fa0e3400080071ae24292021c0031caa03ec788901f017e42f4b71879d103a042402183e107c642e485d849b1dc9042685e901f017e5b8c3cb87570006395407d8f1101fe42ac072907d0136042424d83e3217502fe0e090b4808703ec788800d0dba1b8c0638d990086010482c8f69021e2c6a001c071000602fc0b4413d833e05ea05fd01f00063eac0df807100c2003485e80e525e242e4260853501fa015c85580bf0e9e203485281fb027a020c03f90bb1fd2046409f413d827a42d205fc071001a08ec05f81f10eb904f6038901f25e242e429a80fd215642f42608061071235443a5823b017e183c00a400380e2018480f8003001a0e2485e80e5019604540a790b5064204f47b4816b00764bc403a90b90e96130429a80fd027e42ac85d80831aa104f60068003019604540a78321216a407c1c490bd018e016c0a9944b14ae42fc85d8083097e04f40cb8d610826005209ec1c1217a5b8c19d879921560ec407e8f108213003406680c705220a6414a9059214a07c402e8325050d030600686e10dba1b8c0668d9905220a540604003801a42f42978003216e) (ReplayFast.packedGroup 6 0x74c04580072cde124496b8972801f42f40e68f11217e11c40298f69008605ec80f81c3017a03dc0ed87990f3a1ddc40e96c91f560744089800f216e12ac09f88910256022c00380e3006a123a007c0f70386076c3ce881d0f321dc43ca808b08e2014c7b4800708b64b74448800b001e04ac0be814882f7073478890bd0086012c85f84c30116014c7b481971182125c25590b70092144422d817b09c2205c92687770fe620dc76496c9081210342b790b91f560f6401284d306a6295c1aa417ba17a03dc80f40358cc60b0c025966f006a0a4413e81e51f2e429413b94ed02f502f60298f6907b20f8c1f490b72172144422485330179081e28884490f7d07c63e980b525ae4e120e6c0531ed20036006901e826f073409b41cb80a63da4006c19f001907169638f10825742ec26b86ad2189010e029816a807316bc20e400d84b600e473d80392156096c72a800d040e01740298f69025604147d5860f038a22241488295091100e612d80531ed204ac0828fab001a010c0e582910072385c0f883e12aa2111201cc25b00723952103c25b008608ec0e5ce5500a63da409581051f56003444481c59c2e07c4585412b801a010c85e80531ed201040e590bf040e0f8c09f825b1caa07147658889092e1d343b7812b0a1a4c0c11dc291011a001c11d93f921f1096e127800c84370f8c3c08560827f113c09f90b8840f072c00680531ed2010485e90bf2176126c103824f1ca9081e23481c48397003485e80ed00a63da402082071caa072c85d849b27a607143ac8e170ee21ddc978812b218214340fd805a8397081c72a800d039610f470b8039a03e42f401c800c840f158c00683f5217a03b40298f6900a2407c0ab8fab040e42e410d90bb07c606fc0208d632a86125c3bd421b8982018c076804100fa126c1ef809b1bda1d643aa87770e721fb45b1831908f614e429f85eb1df9081e80f81571f5606fc85e80531ed20a4c21e90bb0936358a006d0bd01da42dc7b68fa71caa1d6c3cd800d08b642fc0ab901f002723bc7d5400da17a42dc7b68e5500a63da40208103217e0034286850f0026081c85c829300b5081e7d387590fe649343aa849f00fa019c14383db1b9e1a4420587330dea081c318831924b5004e0298f69020a12a2006cfa70eb21dc40768041001a004c09541039f4e1d643b880ed0a224b74009800c808742f407680531ed2010410d90bf008642dc22d85111f4e00343ac801305f1010e10d90bf0d4e42f40298f690082001c12d90bb093612fc02184690205096e12d83e1043642fc35390bd00a63da4020813f055a430426180432412125c72a856100a21e02156c25b0436014c3d7816684b7086c85f86a7217a014c7b480412172113c2608043093642ec1f1901f0982014c7b48041089e010c24d90bb092e03b468e88190f36076c6ef81c31fd2261c860421b8d4e42f407680531ed2010410d825b0a5e0a4c85c8287216e072c80f815721763eac24d8b6326ae026a143c4c1050d0a4e07680531ed201042a2854b21823eac0fd81050eea1d5c3b78fa7013604ac85b84970a1a0144972425b8d4e42f407680531ed2010412d90b9087a42ec24d84bf2c22026a12dc6a7217a014c7b480410982096c85b8287893e111c021425b8436093e003933e84371a9c85e80ed00a63da40208e551eda42dc10d8ecb038a1d4c24d881d2176072c21e90b90982139a10dd0bd1caa3db485b86a701da385c09f83e121762df49e9849b2c2107ee0298f690a5e152cbb68faa83bf077c003805303f5077e2ba93a283970f8c29780531ed2072c09f97270a9643047d581cd2c861dd48e887570ea23b2c72a8051203e15d43f48f2e839742f40e58e550aea077a0e5c1cb203e014c7b4819f007107ee255936124c24e8a0efd3a31e22072c1f190b9098214bc0298f6900a2107c24b81df217e407c79792771dc9077e0298f6902ae407c7d58f2f037e04ec3aa41cb87c614bc85c80531ed2113c70b90bf00a237642ba841f1e22407c0ab84971e5e3eac3ac877716c504fe003813f0396040a09fc0072182077c99f813e83bf0f8c21e81df0ac216142cb90bd0a5e014c7b484c303f63ae47d541fb80a6152c0f8937b00a2107a0efc43d0a5e001c24b84ab1e22077c7d5933f03e1077e0298f69039a590c3ba87571e5e407a09fce55087a14bc0298f6900763fa40ef8497095642f40f88f1101da3eac0ce813f0135077e21e8deb0ac1072eb9390bf08d242f20ddc49d1ac505ee16e90ab216a04f607a92b6826f041443c41359d92561c96e410d9f56042608287ac81f714cc29e84a9217d016e585805a81e7125c24d841f00ae3c42073c0531ed207540e98fab203e3fa40cc88ee80b742f485b805b01e606ec85b90bd00a63da421e90bb0932407c6b18f1114fa3b8a02dc05b216e42f480f80e701e7395406084fa81cf10f425490b7217a42ec24c84bf010603dc0298f69000e018c0df8d631e220214771819711de48cc3cb879d0586201c40e80e31af6139426d868721890306ba5929518d1016e0298f69216e42f400390bf00b63eac082901f0bbe06fc3d9819f03323c447f481d31f36178202dcc070bbe407c85b90bd217e116c0298f690a2205ac52c81d500a63da4003819f03323c447f4804b01663e6cb6084b080a7016c02980f3216e))) (q (ReplayFast.packedGroup 6 0x3c4401d90b7001e125c9b0819703b61e643bb8003217200340864003a17a072c788803b216e001c007849726c2015c05a83a3000642ec1f080f3084216dc87a400f83963c4400780610025003e00590bd01ee000c85d84c90386020c0078149252e1e548d0400f807642dc01f8fab0086003496a804b2189003685e90b9001e385c227800c801f000c85d83df0e9e493485e80f700a63da4037800f2c2a3952021c1cb1e2200ec85b8057010a002c85e80f7038616ec00190bb00a63da40038799102e076c0f091bf032e066417680b1095e3fa485582a90566044c9a6850303fe167a01fc00b217a03dc0e180430096431401f87770f32468201fc0531ed2041401d90b7007e002a025c2d72169010e0298f69020a00ec85b800b217a03dc00190bb0992139440b877716c61eb42978b0b217100fe5b187ad0a5e14b485c403b83963c4485e800321760304009400f81f6002a006c157217d002e00190bb001612fc85e400b801a4304021800b218a42d40e090c1000642ec04180531ed2001c0258e55007603bcbaf800f0ea20b3c3cd80e71681003e030803e8017003c78880531ed2067c074800b216e42d416b81c1001a430400190bb0106059c99d90b900ce48ca007c00d2182003c021c043217900fe3c2975e801f002c85b90b505ae00348608053001e42e403390bd0382000c85d8083000e03dcb489233103a065c0889360801742d416b81c1001a42fc00190bb0106014c7b48511007e395402d800b038a12746f6405b800642ec041800d217e42d40e082d7007e39540298f69258e3c44074849d2ea61d8a01fc06108c603bc3c2803e8097072c0e24043a17e014c22d844f216e42e4007d33b02cd0036860800d001e072c0e28e16801f014c7b490c10086395401d80ef00ea1d4c40e874b0efe1dcc3a7800f000642ec00690b9098e019c04190bd03963c4402b805b1f5604140df9245109e012c0e98fe9216a0ebc967405ba182003c0e58f1100ae42f400690b900a63da40218e55007603bc03a874b0ea620743a781d5017e012e04280032176131c1ef87f7086e019c0418007109e0b0c28080e32156137486289790d12429405e84e28087093c0074013a58e3952007d0b7000642ec00690b9098e014c7b490bd01ee126406084e11caa205440c87570f363cbc7888ee3032e055c009400d80a6151497884d9088a0fac6c6805a8007000c0e68f108007000c2568d992432010c80f90bd00a63da40078fe900fe06f40cc804b001a001c16190b505ae0b3c16490c5215619d41549187051100360298f69203e003c7f48199037a01fc00190bd095a003479681b3073a012c85a82d7059e431433a87668097130403380f72465003e00184ad1b32589c0078007009616747b190e30036061c058404b800642f400690b7088e130480f80f7092e430402581c303b613840cb881702d2493408c8e54801f000c85e800d216e111c260901f01ee125c0298f6909aa120c860804b0386076c27081970332204c7f48bcf269a3eaa001d01f001a42dc0298f69000e42f407b800f01be12f426a90c10096070c0ed8197033223040598fe91caa006cba5818f0e961614001400fa17a407c00690b7001e014c7b4812b026a14bc2a2854721723eac2608447260a474c5b14135808604ac0078d99026a3954460966f074649f209ad0bd001a42dcba587510f361304033812b203e03dc04580531ed2001c07380e3058604d47f4859d130e1244018801f07e207c209ac07f037a06645a1412ba03e42f407b800d216e43040e1804b03b607840cb88c11caa117c0b48dd480971e540258043001a42dc3cc874f2e96395492690c1023303ec6e7410791820d44b3740bd892e4fc2025c52f001a42dc00787f70ee6373c85c854503f64302021c43d217100360298f6900860034788404380ae001c25580b328060f8cb96841e801f014c0e68f110086012c05e800f216e12ac10d400f823202f40e68f110086012c0078fe9217e014c7b48007016612ac7a690bd216e116c28881070ada14bc02d410780a63da408388350ede05ec96e40bd839a3c44021804b017a430485f80531ed2001c85c8533025602cc24b84ab217a42dc6e787ef26a904ae05e90c1217e42e429980531ed2003c7f48107039a3c440cb8135216e077c85e813f04c502f605e81cd1e2204ac05780531ed242fc25590b70a2242f422d8f4d001e3fa452c80531ed205ee0cc901e8257073478880bd095642dc85e8497000e04ac08c80b08257014c7b490bf0a22012422d804b00aa395482c974b0e9a1fc4107840c817b014c7b480bd216e13540078fe9039a3c4485f812b003e012c2468e550b0a118c7a8901e825702f485b81cd1e22001c0598119832e407c0298f69217e003c7f48107037a1ecc85e40bd839a3c440038d992806164c8d39360806b041c0cc8783259d003e0e68f11000e003c860859d03a600d40cb8f630322006c018811901624e046d94035a17a42fc0e68f11001e430426a859d28b642dc0298f690a22012401a8fab1f5e407a01ac00f2182073478896c1222a0734788800f21825b0480f81ab0b3a065426a945b216e022c85e90bf009600d424b80bd030636ca05ec45b00a63da4288804907b20fa420490b90fe6205c7724035839a3c44025800f218216740ca811309aa) (q (ReplayFast.packedGroup 6 0x17340438904817300842e480d1016200fc2dd80ad032251c43749017010a195402f8fdf0e424f042e688c129de02e42f089112e4a217400d85631c46053c1ea94e306be04d40be8e9b1c0e078c30f8243067e29940d440d183223e0a042c021010a03440c88fde81a302c440080d1007e011c04285b329de172401086e90b96173482e870301c64dac915927516360404482819481a300fc02380850b6653bc2eb85af01621724010958f0dd21aec36080d110024c3438180ff14c24dac7108de9159a117408640d1804202260c886c0810b02c40428801007e011c01086e90b9a1c8482e87030bc24ddc9fd922b26d60d1c60a9639074a1b8c52b8b3b1d3d021601f8047004202c437490eb2ca2172c2e68191202e53bc0428101010f17840b083d4810b297c071945505c900862e480c70112021c01f80b100420214a0d81b128aa3cf4bb8408581e60064015803f010a597c10b80f6810b03cc15280210b7602c40428f610fc6064a042c5bb007e02141cd81b2810b1ba406a8351005a11140428019011200fc058958f0341008606880f30056031c00c80ad007e02c4ac785bb0dd204641008217270e4b041a882a5035607241588d5f010a00b400c841f13b600840e241c9810a0224b8d85e0804300843e487cd10da225c58a898511721cbc2f48ef70ccd0716935940e83570344079802b003216ec0638119042e4e1c96086e9054a080439180d30462008405885630bae1c840d58801162a223cb1c921f02370c4c19640f3818e006401f86e90caa38c4a4b85d70afa1c84a7286c12d120f3408d40ad8d06539405686830112021c07980ad29e21a0c0e296e72cbd071605680d50b9253c40168683088a021400c8089007e02c4ac785bb0dd227441a882a5036606863908d5f1d3a175c35d841f13b606847a441b38562011c0d54193873e0a940c981ab805a03542228085010e27dc4ec89cb132a0abc49f84f108623bbc61340f781a600ac118802d01aa11140638019236a011c4fb89cb14222652056c5c9038a1a0ca7881950356539435d805f007e02c4ac793c10b96173430082a50366178407b862500065b8442e82db0a3a02b207bc2a50d06017c01f80b10dd21a9c8989037225e45e407b808325be0734b0d828b21d20b4433281c913f6337c5e18b0d0fd60824b48925f0ed5073604180f7173a3c8424d8c89134229ac34681d7252d06ce9e0805f007e16cc2d785d7173a06cc0018625226244bc79091330936052e0a58c72839733ec56a41c58d0606aca7281bda8aa0dea0d9c2db015906ae0c894f0834346dc91b4195816206440c9d455100106462e585cd0aed061e1b18b7e83072f0c5d28bb5067a2ee201fc0b1127654947e489c30902060c554905d0e064a14a78803e830716c495581870caa02c4a928fc913860644999860f09024b1c2e586e90e42247cb52893b10ba060c34186bf0aee0a941bd88010006017c31294648307061c42e80b12a4a3f244e1865503224ccc3078481258e16c4b52893b007e1c8c35f8407054a0dec0c18002807f1c9c05895251f92270c0c3865503224ccc20c8481258e36f42e585b10dd21c84955891f2d4a24ec35c8a5f0d3e029401f41918e6e21a201fc62f0ac616ec37483f50c1e1054208860b047e00fc1898969064a0e941ea835f03261b243628a6d29c61c344478893243e208443181a1032a31c40c84195a3ce4abc0ca41a184c6479c2788c32832704d4329870d111e223490f8821110220ac0c985132802065421885e9187100fe11f85630b761b94b1c84eb232647148b3803f24720e5c0b1835f026a194c386888f1126223490f882110c620ac0c985410a2606542188c3920c62cda0cacb552a5e2b9a0c9c51303232d3ca978ae0826b017c28d817d059a04d20c3c9c30b625a94a92893b016215620c0c71f071e0e4c193971c82fb2e846328ad502f717a4b34415380ca4a5a08dc2b126190466058868314be24ec023805f140226944ec8a2d139502c6a0985ed0232596437485b10e42046c15a846701fa08bc30a84190161046e08c85ed2cb216c4bbc81a102365a94071411b823216c425b848b2a4a36f48de92f1082a504c2f693412cb21ba439097790cc61a9c06580e5060a0c1c3d0873b0d2e157ca0494e50c1e0a940a9961b1b76046ca06802f06f6053c2fb80031f2651940bd82d502f905ee0bd912482a70a94a0486970cc61a9c1d287e507160dec001815328ca06040c1d087047a3a220c0c62500be1cbc52741538bee152478e815303260b4c0bd946502fb3b0c26786251f4105ee169913f1f7644dc80184c1067e28ea0b4ca79150629ac0258ef48293299c5d0926918a504fe91592871bf104d6025852082573a9c2648ea082330894b20411182e60602086c72f08d903ee20a865c81e755dc1cb40e78e3a1b5c1ca40bf8e3a1b9205ec5b12c1d02d61cf910681670fd474340758e0e04b4323836c80df1a0c433405b897602c4a348b3e80a70c7c1a6404b950610c453340438066007c10f403f8a9e5baa009c46920ed003e007872d001e36b40079623054a003c00982191a1e1cbc44794bb0ac600eca0f85071c0900ee2d885b3054d004e627800fa45208643848bf0801b0d7cb4a82a480170c5c79f4007938208ac5a64003a03e014c7b480070016070c85e81cb01ee) (ReplayFast.packedGroup 6 0xd7c13040c7866a34bc0968b1e81634a8466040ad892e0a9a048d2270c6502162d8939480c32e2c323403f8df20242013c12d030d001e09392f88003270c0008fa501620004042800710021cac35c94cf07a5001e00380850caa00fc0138c2f263e1a02013c0850caa017c003802708620004030931f1fc22a0a030c0850caa017c003802708620184096931f2ed101860138001010a195405680070bbe3e9402f84310af2460ca718b6507fa38e2013c0850caa017c05880ad0002314c6328c3d0bd210ac0138a67024e494c2779213103e543c4be4027810a19540588c650dd216ccb0d8b3921622e840e58bd6800f001c00085df0af2009cafd8442804f0004a0593ee800f000401f80b1000e12f42489175285a12fc8be4007810a1954013805f015a001c000803f0162035435c80c70bbe03440418c9f01de381c07880c90482078c030815902be090c163822b1c321ea470440f195a659ccb1240ef8c1e55acb12852081a3001c04280d50d7200fc05896350002444c750904522ee0184068824321b10356000872a81a350248798ed70f3624d41e0914e818f031c71b80f51ce9031e07880ef205901860e181cf2079009e06880c7010a00fc023860f00021a9c06a80270d7e2b4c030910b0486433a030cecd285a01848fd8ff280c3436406090da804f03440638085007e011c30780b10d72397ca02802721ee436486d80c1219d009e3538085007e011c30780c701a21ae40588e5f0622200c013800101aa070c03040d5a2c245dc060917c804f009c82290412056412c0a0904680c3000406880850d720354063803f008e0c4440180b11cbe3c5c030860f0d4e213c40980f7004e139c82340f7818e0184068803f008e0c440588e5f1e2e000404286b901aa200c42787950e5e24d206ad179285a45f2068c03f0449031e042803f008e183c0038001016238dc7538e950386031cb1a849309223a8c35c8e5f06225014019801f01c2033c7558e6b1be2396ca35830905a2011424f806505221cf2063c0071c6e000475381c3010a00fc023860f1d2a02c43538ea10256020c06386b91cbe0c44a028ea31d5639ac6f889c71cb603b41688152818f0004003812b1d42021401f80470c1e3a547538e370d4e39d407a8ea30d7e126456984e51cb6204c03282c7028902b600094d2810f16bc9c54085810a02b42bf803f0db21844ab58095010e031c2c1870306f5021e0568703016202142bf803f015a1b64309861123ca025420f80d110020f84ab582010dba160c00386e9042e0a941a88de902c64d34a2b8e7f010d0346a48922a818f15fc01f968928d61b0205cc31516f102b60008728812b594c309408797320522042c0010bbd001e000803f0dd2001c04286130c2e1b8436c805129a64cba042c007236e1b02010d00111fa40ea003c001007e02c432a92c70042183c9248229236e01e406385dd0bbe58d498f871f02c2055c9f783d7054a001c381835907e607f2003c801000e017a010c655007e011c02f92c70002177447c85df1fc21c7c0ae857902c2008499f8c352682479458580cb07ae5c74152854900962874104907e804300042ee871f0bbe05840ab803f0caa011c02f80b12c964b1c37486150dbe1b64b4296cd000e0f441524007800e000a000c5cd010e025404285c9004202b401f80b10dd2172c1a886010d7e1a7c52f872315460a9400080b90e3e178447c856307364f04ac785bb0dd208fcb1c86e115ba0c8c06a80470576185402f94e3055e23041fa80d114220a5a06ac60f07e6084a05cc6e9016200fc05685c9010a025404386bf00020a94391869f06a24f0431780210b761c846af85d7047e02e407980d501ee0d7476281430202027c45486e509d6041c0868119076e394479241198e5e2f1a086cc91187231c4531410781a2017a07bc6e115ba0c8c1a4971b1f3223040b240f3863e349206ac0d50c520af206ac6e91182027c1a0860f265e55ac55e40d198ca30bc7288c528173175c3748351007e02c45a982551d7e0d547cc8add02d6041cb8d4001854a16ec400837b2db6017c00080d10bde02e43908d5f0bae538c17e8e591ca2052a05cc05f045608e2043c0850042021a04ac08500421954043c5cb0b9a3c2a042cd21010e02142e48021015a16ec01f80b10dd202e42e6805f01a2035452f80e5012a2c0463e8cdf19f608241778bb92c362a2403487b90f8e0cd409388f91939025602f80b1007e03cc37a86e909e202546448adf14b617a467d82ef174a586c53580f7066a049c47c8c7281ef1f243e187bb240a1cfc14e858d062609a4a7f4095816200fc02f80f309e21ba472889ff13f62c3410482ef01ee462c2c6847308ea04343e487bb00d20a741518a950936127404a961b030605d40bb826a821b02c410486e9066a58bc5e1961b11f22eea07bc20901621ba441e883f0f8e1eecb1780691786586c54a40f3933e31e465c8ccb15f239442f486cd0cce505ca9b40d5810a017c2e480ad007e02c42dd80d518f232e46658e5111f2538a06ac03f0b7602b4042805f01aa17a4079888718a62c04320973328aa2dba079c5e9185e2b7c320973328aa2d3206ac5c9278202c40568085010e017c05c8c65086206f489b40d1983a302c6008a2d17cd02e615280878042064436080b90042064435f81911fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x448b807d2a5e23d203ec08706ca01fc03e94e91256080408f804719c65374467938f13690a5e000829711e223d214bc07d010238d2149d36f125d0a2671e893684ff00eca0f40af8e5a021a037c08700de1cb44b0406f815e021c03f808300de22d4000895504fe200448180a912920a4c470972d129a0a243d0920f2a610a4e03e80811c564b24a8e427f8fca00044aa806f116a01fc041895d05264dd4470886f2e5a21044a6936f0511039e7a0842726e901be13f806f0fca2572037c06f11c20a4c073406f80de0204057807f052e4b9c49089c312a20a2c4a685b50dd64e5214bc001041e255213fc197010e0094073c00112a902be043812d06ca240a037c087032e00044aa802503ee0a9c10080810fca1c0c393806f12b9021e04380e7052e240c13f88e100fa0204a9782092595021e057827f010e1cc447a800111da4a6446d82f50be60a5631b87c910ae5232057c20905de0a5c057807f00fa020414d87bd0f224e3c14a88f912110a5e94c8086815f021c0578297253222ba14bc0af04fe22ac07388b5052b0d8418a807d01020bbc1048338851701fc041807d107109fe47c8087015e01fc041808105161e343c787890f8e21b490287d5052a4dbc2c785910b761b242788e3d29f626a4494868304fe19bc4d94295810e270c05780e7118625444d5812724fe4a64485428b938602bc03f807d052a0a2c461938f13550a5605780e700fe01f445a938f12990a2e04380af00fe020c94c828b117e22bc9b7883d0f8e17cc46380010e62233a145c0870b0601fc041828b2972163a145c087253220f43e38295121217cc4d6800105150a5603f807d271d0a2e39889b4830b53542ca8fa4810f0a5405788d700fe01f404388430f2623e49c789b8815f01fc04195c50b6602bc3da92050faa270c71e89d7127a4dbc1ce906d137102beae280af11f6039c4b3807d0102273c502800113aa2792057c9c32b8a02bc4d1808300fa275c145883f101e53d44f284a507fe264a057c2972b8a01f404080af19c627940c289d7051620fc436937513fe0a046918350830b06146a74297ab8a24f4ae28e3d0fba210414a828bab8a021e03f808326de021a136d36f1359062e4e1956081cf346413688d701ce27fc0c589e50002281414b88fb051626e403f807d01024e3c3c787bb10da1abc14f428b84da235c14b88fb01ce27fc0c589e50dd201fc041807d010216bc875893d2e721f6c3dd880f10da0a2c1508c0f0cd90a5e0c589e50dd201fc041839f1286275c1568841052e021e2c8858f137213c42dd808713910ab60c589e50002281407389ff010221bcaae82f48317039c4ff937510de0a4c47d82970c3a26e2073c26d11ae039c47d807f00fa02040c58399127a38f43ed87dd0f76203c3c88e2b271e27944dc828b162211fa0c5c0e711f6062c13688d700fe020c03e8721128616bc4eb88391371062e03e80810dd61ba44dc89e5052e1ef471540e784da235c03e8081073e18744dc82970fba38f449e8281055a250c0738d230316346c0938d3a855b235c03f808300fa20e44eb429784da235c03f807d0f224e3a14ac9c313ad0a4e03e808110e109b603f808313864c7c4eb89c909e209b449e8e111c7909b61d0826d0e2a2472136c17900f616cc98a8a050b660e8403d807d036a23ec9808d9b0dae09b2145c3f5010601f40408e2b13ca538420a89a28513270c4a8428785de01a2139c01904e509fe7fe85fa84fb2a642d4839284ef00cc13b427380565de413942778bea09fc1384273843a3f6a138c67b208619fa135c20f160905160a2872684b7113c4504255968e5472127d0992122111c84f424780ca5bc2120d18d1bfa27aa11fcf6f1ee2116c7b5420b841e100c105833084770b040278e1284631594a73422f8882110c0198c6c84530bcc0344225a97652a4447422391f25d1c099856317a2218410dc373209e1782099c0011419016e2da840f002e105409993ab00b5084e52f872683ff0b7490841fd8ba635ca0fdc711282907c60f884bf254d07c682384c72099079635c921083c728a45128a27092a28ba0f0c12d06de2d920efc3152989076e2f28aad041e18dc79c41d78bf2083c10c909a83ab10040dcc127041e0cd41e381b90f9507368e78046839704b41b18b24839339d48579111048e1c4473741c78aca18b20e2c12d24f104f60e0813c837b0d8c6a441719e8a05c20d9c6a7184106c65c692028357270c4b741a9825a4ffa0d0c223251d06564b690e2832729bc22541878db2452a0c1c3a31dd505f609384ef2862309a0bbc40502eb000400a4163873e355a0a9c6fb16bd052e1859116829342047214145863e55149a294d4812711dc0b996a313da49bc0e087c90f861f2c43692050faa1e448ca858f26f2069436484f509ee09c41398093011e199c268923a81d717b400f841b24863e7c23f93eb22fe038424640498422179c18b826f24d64b9cae587c90f8601243dd886d0faa38acb3686690cda4bb4075819d093a0b5c26581c724a9050e09683631701050634c926a826b0bcc095c2090d3254da08cc20f05de343c8f6410d87fe192c10794ad1559041e1078bae82030d8c115800281ef3e445c640f5954e2bb471c8a1c81e30dc454140ef8afe403a06ac0150cae39fa068c65f0c2103261e983d105ce) (q (ReplayFast.packedGroup 6 0x247d14005837e41f44778005008a1e6489687770f824d92056c03700ee004481d80ff01ca4b1c7938f7b015a49cc7c2875b0f3602ec4778fb881773c9c7bd8f850eb61e6c89e815722825b8c0e1914326761ebc896845b1315004689a8037227a130481d80ff21fe0394963807701ae450422780bb02a23ee429b8011037e04ec0c640bba07643fc7938f7b015a49cc7c2875b0ebe1e6c40e80bb05ee347206bc03700ee40ec07f90ff258e055c7dc81bf015a04dc1e09122815b43fc793804d85220a644839287210900de03092c71e4e46d4924933f009a42148968f7b01da450c01b9135099a040c3ac8799015a45040ab8fb91ad240ec93981050a7a03a406b8f8503b221ec87f829107760b0c18440ad87b6081a01bc0ed228646d40268037267e492496380e1021244b47bd91410a223c9c81d92730386358c83e81bb092e02b4148913b0ac21c641bb8eec81c346d40268f7b267e007c00e92c724e615e40708444821346d400f8109087d03b68da804d003e03b489a92ef0aa6265a076d2c7236a013407692731ef504260cb91b5267e007496380e1226a03b6076913c820749343bb8ec92282055c0848fb881db018499f912d07b6019c8da804d1ef649248428037258e3c9c24f8fa7088e1d6408187f32282102c0ab85ff040a041439c40e180c212f4070912d1e4e134c26d84d9227645148a1913d1cca0f740768fa70eaa1f843f6847b0cc63794147837d2246073c1dc8247066e46340014137a58e057479393e7135e3dea06fc20f19d1021e4e1818e806b1bec02f863b0d4e08ac04387230069021e36e89eb04f61c0c3809457278a4e041cf814313861cac35280df097a2c743b486fb0cbe43947d890df026e3dca01ac0dd0dba1cac12c91db060200d47ec9456806b1b4406e839f01921bec02f822b23b61c044e18143060218ec0c4820d0e420aa4173872b0b760d8c18a86ed0db2438cb598087006a1e8c42f82651a660882043c72b0e06021c36c867909aa1a52110cebd152a33a40178c5b137e14947cc420d8e5616ec1b183150df6017c38086ed0db21b744f5867b21c65acc01a885f1a6633a498b8615095e36da01ac22b06c60c5490f883b04425424495820d046617a4342955d110243348148fed2a6a0e0401a423399be2a545e18915199506261738363040209846ae87a282871c0c70d83d281bb032437d805f0c760d8c38186d90dba0dec080918d2db648bc33d865f224606248a240c98df6017c38187010dda1b6436e814317023334115831501920dec080918d046a5b6c119922f0cf60374070872b005e00cc90b8bc519e25ba40a7844506863fdc87385e91f6a447c3e8853927d103261cf86fb00be1c0c5c0822b0e02333436c89c319c213c49508ceb262e2a5c0a185af248232c44958e390f920fd43d386110c2a18bc06440f58df6017c4e187030da2097c13684f1050203d45c08b0f04124664a9783d319161f24173905681eb1c0c37d805f0db202dc1448aa70c7608ac9508b071abe094c07a892b05170fd43e486150f4e032610080c885131c0c37d805f05021b4436d80b705060bcc1049199169a01a43dc87c7066a047cb4d8a6485071bec0de805e850328d450e81bd152d09b65b28af9037a333212fcce116de06f458040c7aa12299406341e195e20cb20e9ccb502022d7205bc25f06de0d7c152941913864c7c1e89695209e02dc1cf85dd0b76072c09681cd06c62a9c51a820902e647d441e87c7018e23e453241cd825a0d8c5b740af86be46e445d857b015d072e0968363163d039e0968363169902de1b181e0815f0d8c1af82a5292e18bc096836b03962c9c5978b711655021ebc988fe8107329466a943516e902069ed8c0a80ff16ccb7f8a9d0e8101f61d0830d050238bc6be80a30726074c96b406f814e5072030c0870e5e021c030807d050613a40378083121e09b4379870d00f74c7c111406f810e0a0c27481cd015e01bc03d807f0102191c073812d1f4a4b9c49b8399016d0a0e03780af010e0a6c043807d0106243c379826d015e0734030806f00fe020497389310732357c3d089ad137a2c0c13fc5670e190736141807d010e01bc0e68647121e1bcc136820100c213a4386856304fe088a141c07d010e01bc0e6864704da0804057807b05fe0a0a0e6c20f010702bc03e89c300fe020c04089cd28aa3e943f286830b76277417a85e92bce19ba057c07d015e277c10780af010e01bc03e89df0c8e04b403f808125ce2e2c49c407d8002018403e808705124c1c0378283015e270c4e983ef2976233c2b1828b039a26d2144c07d0dd202bc4e1806f00fe0204100800113a60a241cc92e712710a266af8d9b136a0a2c467426d810e0da4487407d86de021a030c06f111e1f5c057807d052e270c447883b010e01fc041806105262e2c323826d1399018644787d710760884043829f05120184323428980fe02044e68e4913ba47cc4cc91950d9250da030c12d010e13a403082210fae4dd41448d0f1d7623ca14fc88f00c2080490f87e5010e191ca74890e80c3088441d87d7010e0184724937505120a6e3f28646852720ec3eb807f01060a6c71e829285371f5c71e892880c3021c0308399010e01fc04189cd26de26b476e8c55054d0a5e04389df00c238f449c407d911e487c3db878b052e) (ReplayFast.packedGroup 6 0x49ca1a415382a632ec107805f02a632ec32381bf111e487c09681c082a7054c02f41c1a4d62e2c5d841538e5a000466241078002054a05ec72f00d7041cbaa929917de07040838bf3179202f45ec84df039e2fd45f78b250df61bfc11581012c2e1c44a0a81cf17ea2fbc5e48be9250201aa05ec10717e62fbc59280bd037a2ad205ecce31492073c5fa86e717de2f2459286fb0dfe270c8cc85b1017a08ac5f5839b1a162fa45c38d9f086205cc7f541cf820e58720e0cbed016e2c940838bf3062a5aca083c00117da083c0838bf503822c940df888f10a600045f6969917dd07060838bf5016e00045f68abf17dd041e5e4800117da4a645f78b250bca1904083885f2b2256c209eca291496284c0a18a7e818b0704164813d0f36031202cc0592a510726915936b0a15071e5598ab5156e55f455841c3974631c451c41bf837e07240e141c580021c1c4938222837f07240e381bf0e5e1cb40fb812d0e0652ec4e1856318120714992922d2c3a05f46e241c9839207dc09693a50e1a158c10d41c983ee04b43f29387263e088c38686c70de21bbc5798cc3000256dc74841c7971607dc09681c329764c7c0e2c507264d070e7d281f7025a1f942e48223162906fe39781f7025a06fc0e1931f17121bc413f41bf8e5a07dc0968373037e413c3788a46838723e45c341bf9e760dcc98f8df307aa2ecc496857683771ba43e7406183ce28c2024c0610091024e0308092834301846a8419780c21cca062c06101890636030876283130184427415799122b7c1378ba482a337dc7ab4045808a19720a5d12d1f8244d20a4c403041e02dc10586cb0d9a181c9b18518826f1f549028173079e4de208cc2092c9d042621c85270a510416093917b066502be238932880c7082411440458002197a004c5f9008a08641078009026e3464022965f246a02b432586fb00c602bc10980ff029204b41b1836b165102be37d80af0e22084c07f8a22815f1c4c05781d680c700240228d192a4e02b4325806305ce04dc9408f1f087e0464019801f190a04241af814b0abe2d2437e9093063e1004082414b8e223ad483281a11c9904268dc94970a8a3432031c009026e158c0f28e308013018c00481fb206900260a58045041e0424056863500124ee442d87cd0bf2086468c928102ae0d7ca8e8b2902a22d720abc0ad2502052c37f8045041e17e410c81091a321bec0e988bb086241fc0e381c482a30bbc2189072829752140318711116100260318109008a02b437d8009290a1c4445d903515c6071c577400980c6011468c8ab906d6083c2fc82190212179405686350dfe2a8408381010dee0024115885f0e2218ac22b906480c704dc2af80ad021218d468c8045041e018c42d87cd02962ae4a9794fd1651052e022820f292e0d7c05681090c6a04dc2af806310b61f342fc821920f60cb41898119213610c4a8282ef15dd046637d86e703fa4a02084c1091a32011405685f9180a2bec108821906d60464177907b002641ba084c64b0159038637a8baa815f42840b084531c9d018e7a08cd71c3a2bf2022c1371f920384031804503f65412022c13701c2018c08186fb1a1217e437380450b064e541cd85af1a9a4a044ce8601015d040e37d85cd0bbe1c44b0b404581c2018c1af813707f602b494c804481c304dc1bc9490808b083c0228e4501c102be963823a80c7525c09b806303ca504a031d1b9015a17e40579561117615ec05685f9083a4a046c392c7138231d4635946318f50116ad3804507fe31ea022d3e32b4e335a01bc73100c500460088d19026e00dc03140119a32018c37d858303e64a64b0b835f25021bfc0848011020601140a580ad2a1a2bec3178315041204d403891110c1e17620a5c0631a32040c02292990b061bfc37d961703e602b45b48aa1086208240a590730aca183c5a88ec102b60722081d299020602b42c192990dfe1cc4602822b086243742b28beb082e05445ee413b886208ac17b90ae82134a0468c8063061653d400886fb0b0636f447c92990dfe07cc1af80ad0212159409d8b5118d610c4115815189be436a084c6fb2532585c31781f30b0623e437f835f015a04ec21890dd015a10c41af822b16a228ac09382311f0e20a40ad87cd021208f419a413b815a2da45428c97118a049c77c41099d4a1c447544063a5322db40848c0906f2018c66c41098276326c2c181088287190411b410996da04dc66986fb0dce38c43178cd90dee08ac31f8aff02861c7c0848bb72bfa3bec33b410984561bdc08483a703be049cafe8a86828704248589395150e2edc09383a703bd04ee5b686fb0dce02b47958c092b9a18bc66c86ff045618fc57f9325196e4a0421885af272a2edc1d390c6826f17e41f64109825a0d845b641038e622ca2056c0ad020504165718c99166a2e9a081c17503b903b6096836516d903a63978c0881c3542456840d7819a033c51b407d80fa0a1205dc731181502b6026917080ef0e6c2fd404d8e620132031c6ff0201013637d92f4808b0bcc17b8ab8806f1cc460140118e622fda004c22b0c82041c1078d16800b4b1c79380370196033c07280ff227a43fc0088077015a0544026806120763ee40df80631e4e00140cb80210ed24e9c2c2913b097e126c0048797102a1d8c70a82ed237d0026403875708f2))) (q (ReplayFast.packedGroup 6 0x17c02a86ed002a016c20080878c6a472c18a871716e22d9202dcb75198233546098315007e159454695f5250500ee00d88008017000437d805f001633c42f486fb0002270c380805f29c61c0c5c0950f0f8600eca978b0e80770004a7a80c88017002c01d8087220e1bec38089c329c6017c381805b16de2a9ca7a8735055e0e6c5328b33054a46bc58f405b8bd21bb402d408780021c0c37d8717161a53d439a80dc80771bec01d96190df61c0401d89c3006a1c0c38b800b161a53d454a94e300be1b641cf80270c7608ac71c828b118900ee37d89c30e02538c02f87030dda17a401d805b862a220442f8d328077270c5b7803b1699002e4e186fb0e02538c02f87030dda0a0c38b8b6f0d0a00ec5a6910725761bec02f85e90e060fbc1cc8a3500162c7a01dc6850bd23d3c23b886b10de21cc4208731062e2cccaab8b1e806b1bec381805b000200d401d805f16b632c40de8aec8077016c000803a806b016c00080350077006cb0e403580b653d400089c30e061c0437d86d900be538c64e8b5b196229e404380b518e602dc01a83c9175a32bc09b87c300765422043c6fb00b60004b03405b93861bec381870100b2017ca718b5b2542329202cc01b017901562f285e919d100ee1008e98806b1a9c01a80dc80570dec080401b8056006c383804500aa4c5c01d8201016a0e7c00089c3263e0f4c17d830104a201647a3931280b30dbc4528223184a52ec381815880ab006c015931700760854a7a839f0002270cbc9807d28e225ec180825104f9008696391b72e35006e0438811005601540e9802b01a2006c6f994550002022200dc02b00361b8436f80591386021c1f780d100aa04bc11180d31b3e13a43748707036e194cb66800123e2197c1fa8933023a0dbc3868021111e29b441081a68043008445e925101fa239202cc0870b6200ac04383ef1386034402a812f003606ec8a985e1138600ac04383ef00aa04bc6b0810b003606ec30586e1201e4714374815f02ba0d5cb66824880ab0344015808707de006c3748055002e016428f805a80ab00ac043801b0dd2270c5308217083201548de40d381a200ac04383ef00361ba44e183990e523cf40ca872681a300ac383800101a204b40df9455111e1a8c8d8921f04024fec08d8f6681a300ac000808707de006c37489c30e0e03441cc87290e4e0654756865f1f01034601580d100024c42068c087005603444e186e90036034c4088a6081a700ac2f68001010e1c1c06940d1810e00ac00085ed0e0e0344069c65f20a9034601585ed00361ba44e1808b005617b4069917f00021c1c2828ac501a1034e01585ed00361ba49b686e4810f006c01586e91386011c04380d301da17b48bf914d065247341468f9e81db03b42bf93bb01db021c069802b0002011c100801b0dd2270c98f8a6101da0e842d987c481db4e9407640d3805600046f994550112021c98f89c3003600ac374804701a62984146818681a700ac6f98001010e011c00d89c301a63094075c0eb027d034e2d7945501a60b8c91587050dc631bc52b408ba6d629840e4960c810f00ac023801b0e4e1ca401586e917160e644e18345263e17340ca8ead23c61b8c19388772e1a053c97090ea803700ac36e80010266011c0ec808b07323ab40eb85810036021a045c1d9005604cc023820100021c0c38086ed0db6270c0db8191003a007c0458ff11f3e03b20c8c02b0266011c36c89c3032248ac943827083bf16bc2bf842d276506460ec8703005604cc023820100021c0437689c311f203b6111872d15e2077c0c880ed06ca04145ac41df844613a41128f911f51076687e802a811700ac0998047138659440f7916f0115075e94389ea826700ac00086d90e0e03440158701082a04cc015910703ae02dc1cc820100021c0c37688a502b21c320ebc02b0db2074e38380450c2506461b28a32830f48ac7cf4179aa8e1ca2045c1870e5500ae01583a12836022c53e8fe10b9625aa045c02b06de229c06a808b0ad103562d9941b02f24c5480a408b87420354a0d8fe10b96038c0528982811349ec7c1402b938600ac1cf8089011617ec06d87350116270c015839f011217ec06d86dd13d60a9c72f947081b73bec612408b81b65154323802b073e022c76e819123aa2f420c8c36f0056022c1cf8edd01b65154323870701125c2c3968a8b18e2328a045c0db28aa191c015870701125c2c8ea819106de022a0c8c61d17a1036e044802b073e035406d81910e6a30920c8c02b073e035404480db0d4a37cc26d87072e160ed400a82a7032246dc1b788750ac6022a0c8d1db0055036e350802b01b60e7c4b5839f1a99036e015839f07a20d7c2ea870701125c2c79d861d2d4a191c5e885b10115035616e83d281170a9c10081d281132b6c015c36f011600ac50f88a68057022c01583b5036e02241b79525114d022e0158647002a1c1c3968925160a0c5498f9221197d00ae1da80d500560064045821f054e036c0eb40d58e064c7c2378f3b28aa3e940fb812d076a00543838f830322150c07f88a701aa5dbc1e6919883af50447c141d3a9760566447872d243e0782010c02102b222820e7c38d1321054e2788136821b073c65d815304c64a642c18b61021a36f463b415380be054c80941cf82a62fec00087311989054e68c81528383) (q (ReplayFast.packedGroup 6 0x4aac8588015025a11bc0c9407b8b664aac85880150016376c5748161083a344c6e3844d08de372a03ac01b006a014c01d80750b66469c85887070cae380a03ac5b321625c3a02cc563245a088a025c5b3255642c4005804b1b6a46a420e8059063e05e4ad2883080b316cc9558f3b0746270ca1e846f258e052a025c5b321621982023cb4b1e76270c06b863280771cb4029803b0036270c074403b8076571c01a403b808e00ec4e1800b00961cb402c807500f61ba42f6808b00a6006c3838ca9274a11fc64783f50e8901ee02c80530036011c03d8dac80eb014c00d804700ea011c01d89c300161ba42f6808b260d012e023805300b2012c396807b80361c1c6548e0d01521cbcb118b3117ca5474a1782de809700d40378053009501be374961a808f014c01a81bf111e20ec023931f1f4a0e74a6a85bb02da1cb4037858d23ea13bc649406f93861cb4029801b01d1015e7bc858c808f1cb400d805300ae01bc0df888f243e04b404a804680df00d4ae3805300361c1c0d880571386014c9d2801b037e223c90f888d025a00d4005926f023e02ac037872f077a378a037d7790dd218cc2f6843b014a295c7f0859b035d015e00d81bf111e07dc0968c1100a700d44e1801b0002014c0df889310da015c397806f127615cc4af892312ae238c4a5943912a501be00d800b006a014c0df888f00ae1cbc0358895104e2234902889310da417479d81f71a1200042d989c30e0e571c7f080e3038a14242dd85130a2a010c3f2811f00de01ec2c6816d035e03f435f8683181a54b45c28ab328822f8a03dc01b2ad101be259839d1ace300a02bd05d1e76002c68480010b660e8c0c183511a9a008c071864f014633ca029c70700b600ea021c9c300b6192201ac01b017a014c0008035037e223c0fb836f00ae006c021872f149a343c505404380862044029803503ee0dbc0e28c7080a700d40fb836f00364c7c563404386de0a9c100801b00ae270c005806f00f606fc79d931f111e1c9c90f83350086000404381272c39010e18f800b029a010c029818f0a1639b405f94d4810f006c0008dc480f7006c4e1808700b20224000807a8113009415382010e5e0222043c03b0036270c3d092d12c3a1cb43978b311b8a0704604406fa63e0a9c02b89c300de000410c406f803601bc0fb807b8e0e021cb0e406f803601ec44793272975015e01a812d037e223c0378b4b014e015c00d807b854e080490f807a814f270c01a8057003601bc05888cd0c66029c0df888f104246f41fa93270e5e01ac284851281631724a92801b006a01bc5a58057037e223c90f812d054e0256100807ba4d62e32037c057006a07dc096801b2c3a371403d8c7080af000402b893b1cc20a9a02bc03520ba002c6848517000206fc447921f1e7607dc09689c30036180407186bf00de1a0c153820127f61ca498f80f30b760714397806b181a49aca9681c2806b002c01d8671004a00d4025c01b1b5900d600d803b000239cc383837b0e5a1cbc5988101182d002e005803513861c0c38086fb0dda1b44025801b00ae025400080b128a20c0c0598201260e11fc1fa80b9111e2084061872d01d102e6386872d195102ce25a8b3106ca03da058c6fb0e021c0c4e180350096006c04a8001010d025636880570096006c01a89c30e061c0404a91a9004a06a405885670e5e300c59581c1149902c60128f14812b015c025801b0e061c0404a8f1500961c0c02b80950e5e006c55d8a71165502561b780a880af015c02580350e061c0436880b106a20a9c10080948163015c025801b006a1c0c380872f15ca0256397801b011202545918b2712ca2cb204ac72f06ca0c54a74880b0f962f84510810c8113006c4e18bdf18062caca7487cb104e227400a40759b5a1cb43979623166201d41d98c1680af012c00d803513861bec38187010dda1b44000804704020224b0d80950e5a2e3402b89591952144c0598f90812b012c00d80010e024c9a044c04b0002006c01a89c30df61c0c38080879b8a1cb439793271662049c65494351811015e41487cd29d22cc2025c6fb1386021c005805700021c04a71805f006a1c0c36c86dd1ce63a1432f93131bee02541fa8f4704024a1ca7a9381016e031c3e588272336144c0938a650706012c6aa40878b62015c883800b00021bec36c91b10cbe0254043867b0e461772043c2ab250d015e37d800b00ae016e34b80450d75015e04386fb00be00d43818701002a46b4b85843100ae3a5c20e91e922c620949f7822f10ae45cc86b94930c46022202bc0870df6017c00a84312e1646b401a87010da216c4685805b0162003c23285b10e02002c68584970da20eec80b90eb1ac210ec8248f8908464bfc02b8f308163270c8b1840119d633540d9901721d62a345de812702e63e24707901080b71bec380803500be00548d6970b010e16c4685805b0da24664218873523520abc0938f8902be03bc945913522c6100452e40878df61c044e194e300be1c0c0588b6480b71594aca400b80b6021c39a85b10e0600ec00586fb01725c2c8d6801500be1c042ee93c10e12086430c826c81731c0c01d800b0df6021c0a387232a49021e381803b0016005437d805f00aa270c38094e3006a1bb474b808701132dd405c8cc080b71bec3808703006a270c01d94e30016) (ReplayFast.packedGroup 6 0x83c1048bf9156e000412b8085020e2ffc0868bfd17b60f24593404b9386002200ac015009502ce00a91a68163005415f40ad802a2982055c015049902a600a87fe814f005480b40a3802a065204ec01506a1025600a919881170054b864089802a4bf2043c015265d020600a83e480ff0054372407b802a475a021c0150e4100ee00a9394805b00cc0168bc0802300548d4400980225714004401180120044480803480230054021807b17720c5c01d8cd5160208440088c7d015a0ffc03f81cd2b96212c6188cde80ff004463e803b19aa0ffc5dc800919c2190c26f84a71096023403f8cc880f70024026c0152c35010e1a880088077000467080bb21fa002200ec01528a1004600889010011004600580090b7227640088ce100375494b5280430425004600a80090e6246946054009803600740048011010100de2bf807a804b137c0014011801200dc008400980021a9c05b801d0012335494c8583009a0c54667822b0dee02b445886fb0dfe38c4684864103f6110c01d83fb0862334486e85e90c56217c43288810e8e14c2004c0ad001223e4325801d151202dc0ea8c9c8023007400d8c0b25322ca400880011806076c602401180360074605931f0021007601a836f003a00940df81f7111e44a41538201243e214ca54832d023e1b2c3028ec080f709dc03d404d96ce00045b6401d8e5e006c601800127b1006e026801b0039021600a8084809b4a64026401d803a23c4026401d809a174400e8ce11772021c0008cd4810f017c580804d025a084414a926a803b02b4026801d00be3e94096931f19724f04022843106e644d2026c8f9009a021c68c808919aa2a2464e86a7252207340dc84010159022668c808716de2a240268089160254bc0da87cb011a025c4138c7d0006022c64e81270462204465c408b8b6a5992044cd19010e02d463e80ad16de2a240e6861d193a0ff471c931f29c5021e396804c80cf1004001404d8036013468c8cd51a322dbc02cc1db00bd013668c801b0002338201dccb3000232da011c8f90069007631c864d00bd00560018023002a007437486e70d7e00ec02c97672e16371c22d8dd68077005400e86bf0006008c37486e72ece5c2c6e5844f1bad008e37486e7004600eca14970b1bb500ee00a801d0d7d008ea148015003a1af401186e90dce0584938970b054a36d200ac023003a1c7401d8015258e0b0201dd75d00450056011803b02c20054b9d8d90807700ec026405980461ba43759742809b013437486e70cc21b9c02686e92e1636d2026c71b009a01646d593c30bb9016600e80031b4236bc07c86a70dd21bac03384c1088e36a420e84971ad6139440981a11b4d01366d78db100b201346d54059a5aa36a422d8002809b36bc2278002807b00d464a403b803a1c741eb804c8047007401194290d81008e01186e90dce00ec01e86e90dce097412180588077007437480230dce365c01d86611b4900f667f803b007901663308d9c802b1ba437386eb0029008e00e86e90e3a1b9c37586592e1650240118d9505720052011c01d0dd21c740f6802280a7114c001403d8cc2344a01dc01d0496091468140239a72086200ec089003a008cbb086e90dce4fbc32e8dcb1a264b1c8db8086803b008c00197610dd21b9c32e8f571a26377407f9341236a371c00e801f044e11046ce8dcb0c4a112402f8ddb06de05846da4023aec200f421e871b0046022c7164023807650a4bb0803d087a014c37486e70dd6107402c970b00462b6202ccdd11bae03046e3403ba8525d8401e843d0dd21b9c3758497083a00ec011970b25e500ee37586e7000650a403886e9092e107410c803b011a33dc384836f054e016438d871d2bee4d4201ec05300061ba437386eb012a37246e0846b083a372c24b86610d4e008c35c82191b9a362c01d84c5007a027204ac0030dd21b9c375845308b2375c3308023043200546c7408ba0d612c201dd4290006022c6eb8d31258e5dbc689906b0075022e00186e90dce054427487091a3e363c96395f880a750a414880890dd600d402940898dd21b9c7ab408780061c6c37486eb1bae344c2238dc7083a11944028051121901d601a8e9680b336d46d7846b1a09014e37486e7113d013637382a48077117c6e34015806a1c22001c003002a00040ee80532679000e0238d19008e005400081dd0e62270c02686fb128e0d9c3738059178e01d459086ff2c2e06f411583c900062ac45e987112bfa09dc9088a4500f601ac0be803b170501ee2d7810880eb4a640234059808e005400081dd0e620dd40238015000216c40ee87311386013437d83670dce0cdc0de822b0dfe585c55880030e2257f49ca8a451706105c0be806a80a73464023403ba72a0e6c33b803b05c23bec0e78392808f05dc0ba804724c5012e7d28f3b0e060512023c17506ce07740238a6700962b5447c8c3d002a1ba44e1800b18a605f45d083991502441c5a28c2f012e06d2025c04702ea26540258ba1073e00544e1931700fa16bc00580da80970e7c0238a6706ce263c0258c65002a270c98b910718a616bc6178093024e30f2025c61d187a011c5338367002a270c0888c52808f43f400a403b8736552c33b4035806a00ec1d1920100ea011c02c81f7025a16cc85880530e0e002c00a804b0cc201ec8d4841d0b66)))) (q (q (ReplayFast.packedGroup 6 0xde54680351386002452e912900ae2ef46528127001616c42f085632426020c40f8fa5063e48142dd80af015100d601a8037151a16e41d08042806f00d42d880372556330201bc037177a270c0048173062e017458388f9194a049c00185650462041440f88290faa1e4c13c9378806b017401b8035151a00e40968fa506e601041ea8b9d1dd2270c8714039990601745838035151a025c01c804f19d500de01b805d80622ef44e180a700122a3405b88f900af3294028c00b02f9013e0da8b7480832c1c641803919d62e2c5de926f0f921eec031403980721f945ba9387160e10cc10c804102e23302020c315016e54dc3e186970a5e1be402f92a90456080c83486710db219e421e905f0a721884a874039a70e33a498f8cc100722ef47bf8035151a02dc020805e806b0eec01a40418dea17a418b8b0713c610cca9b8b3502f604643e487c305d20bc4345816f02e61eec4369697031a0a8433684f3100e025c23c4039a70e00de58383bb005e2e2c641803516ea017ca388a8d173a386c04b843304320c6a01ac0a7182500c61cd8031036633ac4e180851abe0d2c0048c83194a002c67484ef00671ca4393805f0b761a0c728403193ce270c5c5808500122dd402f8c83270e33ac03e83c919d100be1cc8094805300d465840218b6201ea00bc583002d00661088334802f00a401880330082521400f931f2372521c01081031aea270cae2818f0df602041898e310c5e0d7c00c88f91b7a358448880d900e24d041168003002e0004017813d00fe00dc5058a1b0276285a01bc135151e050c529402f991a096c4654029808200848dc94152b8a040c47c8dbd083e014401b40218052177c010802e80531bec014931f08dd00a6032802900ae013a014cdbd0bc21c7c2d985af0bbe16ec2e48039138601e401480192cde46e408186fb0426056c07f805d01461afa02bc019290e015c57282090e6209aa02bcdbd0bc216cc2d785df0b7617244e18079290e0064b3791b900ca0024000861502b6178c02e929902da08247bc8057107a208c0e3873115ee570c5524079803201944e1800914da021c217800108fe082403c408780ca013e027800280bb320400140398bc216bc2ef85c91b7a46e4081971d0b7616cc38f80192cde0194001815b190200e4217804f849e013c8478449212d013e227845b211900e64e18a6d237238c4001801900e20194317835f290e0024000847f0c2a1b842f88391190a00e402780792532017403f831d025501e650c8a0f14363f3c50b40659c62006437d936b2456086430780410bbe00bc2e4900d0115017602e82ef05e6294a02ec70f1411006600c85830083177c010c5c92501006601080190b0638c4017805d0c1e2a7c020404f947a28e45208fcf147d01066de85e10b5e1092017c3410005008600c8583237238c414889c30df601e40278dbd0bc2177c2d985af0b922304056821d00021834307846f000646dc924802103764a640aa80cd0cee00ba01cc06521a900be0728e310c5e39749088589162e3adc7c98039008201fc017806580ca434c22490da80cb113c22d90ce805f0194169802f067e3b7c22d8ee080ff289451984df03c5010611f8139144a08ac5344039a1aa01941698041005e3d7c7bb8f8f00723e32020cf1b1e6a3c147998039897e0312017c041013241f43aa81f1031100662c1802f003203fc06585df180e17249408037800617842d78dbd068247947ee8d7502c9006601781ff0df6160ca4391b91c620c3c08180011a1207ec7e48601210611bc0018019236a0d02017c02f0d264832017c5832372483438f82b90656040c01780370b96177a017c58323724834081871f057216cc4e186fb019a177c2e4921100724d346ba802f022a045c91c867300fd00e690685b10b6616bc4608583013e05942ef85c92372230437d8d1b021e000c04380b0806f56d4071401d87363bea00bcdbd00721782009c0b701720074035801717b602ec0008bff00262ff40c589c3016a0024525800308ee57f432883fd156e0c2c3fd8209221a446c3079074803b005c5ed801317fa02ec0008bff021a1a142be85af1386176c00485bb1e9e394443584eb0d9a1f1c9fe8ed0802f02ec0008bff00262ff400e8a4b016a01ac00b811f021a339c05e401d97fa02ec0008bff19c657fc55b8cf91711004e0098a4b016a23e40354013806e00745c4803719c62adc05d8317041249ac3e588271386004c4fe810d19c62adc0008bff129e183c91381bd0c662c9a009c00117fe000c0868639156e08242f692b108fe01ac28483f50a260c2c3fd8013026900de05f8a4b017657f406080bb0df602fc01b8a4b0bda270caff80ad051a48ac13840c1817602fc01b8a4b2e5a09d42f6917f2abe270c0754037806e02ec23f8a4b2ad61becafe89c32bfe0a347a340bf817e00de05d810d00022ffc4a788b3164e06f455b89c3006d02fe05a806a817723e401a8c0081732fe410780b7021a02e4600880b062a2c9c0df888f10a62e4205cc04b021a2fe405c806b0afa02ec08f8de109d64a8405ec8b3164d02ee5fc819b041e02dc693810c8173043427792a125322c9a05ac1270a1a00d400589c3180200240be8b89016a0cd43e487cb0f4e209c909967d0ac638c43178003021a4a6423194db164d02d610089c30012) (q (ReplayFast.packedGroup 6 0x3cc0828dbd000e06d2004c0a711f234641b980ff00120004079820100ea082408240759bee009c47c8021262e028c09380c10792017a004c8f9014e346400080f3006e02dc08f801b0cc200141b9820f00110016002816a8013000447c80a71a3203cc00d8661006e02dc07f80090432008403a83151f79002647c80a71a3200040798037023e40740cc819f1fca3c3c963816503a2044c9e2971d2dea002452840738e52534c005400380e6000a06ac3f9000502c63218002814b16143e940098b8a0022051c5a7001100765a5801c814302dc0a0409f80023092044c0b7077d00ce01980d480fb000403e407f873e09ca02dc0b719f1015605b8260809302dc132402d816e099a00fc01f0059011e05b9536807f02dcb17403b8206011a003c291000d008e05b96b280330c5c18a807e8003005c000801b003218dc02f4019804600ec4088017007e006402885b10002006c02d80270bce015435d868300be04c437a885f009101564e18009004600ec4088017007e0064028805b1b7a158c01380010036015404483f51fde216441380c30afe027a044c03b127616c400091bd01fa1aacb52821280ab00ec02d80170002006c01385e7131a1afc42f868300be1bd4024c627008310c4001403f9386016c01d8dbd0ac6025449d88110b62005c013800100360d7c2bf8003001603bc68496a5069e084c07e86c10c5e54ec1ea8cdc8033005c000801b0076016c013803f0422329c00c83f50f9246f442b87bb011a3d04151862f0ab900fe01f80170002006c108803b012a24ec2d8805b004e270c020800b1a125a941a7821301fa029436080ff0c5e5ca2020d129007500fe00b80010036084401d80951276270c02d8027025a1c0c82e8f3b1a12038c1a780a101fa1b0435f862f0d0623444fc831308e24ccc07d8088807723e4011805b0082270c00b800b007602e401f8049010e3cf4394839901461c9a024c0170082030401f80af0016270c00480e702f900fe00b80410076029c05c403b802e000400d8041004602f410880b100b6009c1dd870b007602bc0268087021a0124087403b802e030401380e12a35008e00b80010036016c01385e70082270c0048023013a3f2438580b9015e00ec2e480bb022a002c060817d007e021c02a80be822b005c7e480410a1a046a01dc01713863f2401180410172000400d805b004e179c0048729263e3e9400580bb017e16bc01d405b802e016a020c04111f2002c00b80010036270c004802708ee4c7c07781150e4a16ec2c5883d10aa000c77f805e822b005c4e18009004e11dc000801b0d062b0402f886b10aa0452020c6970082002c39340418d2e1c9c24b89c30d2e29cc020411b91f2030201dc4f12b864b4c3ec80bd2e5a00ec057915d010d046603587310051045e05a87310171045677f8002821f0fdc1e18e248047000432d401b8046006a086c02302ad03d601180f48217008c0e540e78046039a084c02305b1041e011828081e3008c07840078046001a082c02304a5040e011816881ff008c532405f8046017a07cc023047103de011903e81e7008c92040ef8046538a076c023245103ae011921681d3008c15740e5804633d2070c0232c11037e01195f081bb008c8e440db8046234a06cc02311b1035e01188f681a7008c4dd40d18046281a066c0231405032e0118ccc8193008c5da40c780462e3a062c023183d03060118c72817f008c5a640bd80462b7a05dc02318f102e60118be6816b008c64540b180462682057c02314d502b60118a968157008c50e40a980462cca04fc02315d902660118b0e8117008c561408780462e92041c023155d02060118bc480ff008c58f407980462eb2032c023154d01760118b8080b3008c52a40578046290a028c02315f1013e0118a828073008c53c40278046015c00089c300a2307401c802711f2002c0278bc30732036a02bc0230036009c06f802300a2307402b8bc3171601645bf4057804649ac3e488571722017a02ac7031f4a07d418f839b28ae000401d8e77030a02ac0c7405186d6014402a831f0e0600e44e18057245e50240794057804601549ef805f0002006ca2a8683263e332c58680e1000500764e18703003a309202ac02306d600e454a8b7f00aa32bc5dd88c50f96209c4e18009242659f42b193dd0046000400d84031b7a322202ac02316fe0dac02889c3264a16bc0048ccb09e21cc467880010076006c58692d300aa017a028c023178623e4027c0231386002401c8a9500a232ba01cc023009e00e460e83ef013a270c02689010016015c47489b102fe06aa02bc023138600e460e83a1009a032c3a080fd07a500e60118039009f008c0278057191216cc02189c314025494b5286490902084c0d686db2d36002a02bc023009a2f0c05b809d161a006c108926b0f96209cae38901199632bcabe8002809f008c6788731014e307201cc00127b900de3288002806b0ff400140338b6601ea018c5650005006e00d8c831386002447c8ca5001613bc01c803116ea1f940198ce8806300dc54680351826270c0048a5d11f2015c5de8031160e006c6528c83118a1f243dd8433050d01060ef8f8a806f2404026800b1386006c01a81b319d6342404e8e97083a19c497491571efe1244877401b93ce16c401b89010016006c01cc0352495) (ReplayFast.packedGroup 6 0x1e40309212803f02dc93580610669003e4088004801b05f40274007805e001698f8001000a02d4025800d062e032c278800f0132007c0568007012e05cc6268003034a009c3c481370041007e0008005008202d2007c01d013a001e00280011952031402584f1016a003418b837d019a02b40b991af024a047c07981210afe5a6c2d78c4b19fa176c2dd859923ea482c41e8843078a0eac1d487c70f261f7c0d1926b26f2023c0f48d351fa90016000800f000a003c003800d004e008c00f801a8047000408b94f5004e017c006804b0bd21a14000873100b20e1498f803a803f1914044400f800e003c01b802700b60032007c0b70042001c013800f001a000c93787c9002b21b4004400f8006012c0068001017a035c03a926f08ee1f243e1809310da481405586670d9257d42c54007816e001c007801501d2003418b805f00960004012870302fa008c00d97790c66033c08c804b001a0df4000801f236201b47aa4025801a0c5c1bd805f0046006c739810101f1005614880010086357c029400f803a001e007800d06fa012c001926f0f921f0c3e587bb0e8648143c8805f004243f400a94551f4a4c7c34185bb004a001c1bf804f05e6082431d959d2316126c1514015a1fa012c006931f004a01dc00a813709e20142012c0af02a602ea00ac00300960dfc03b400f802a003418b837d0002003c08b873100ea022c015862f01da011c3e48743004a1ada015c5ed009637dc989917f2c021152007c001001d0056006837d00020e940078001005643d2006c015006600340008117001a02f400080b5171602fc0de805e801b015c0068001006a0264104804d015a01a43dc87c7066a23e407940358e62015c006931f000200d40458051009a012c5c583992d2a51c400184f101562e74032807300be0084120892b0b7618ec7e7822b0f921f0c01387a7240a17b407a8055009247d46af820100e205b40dd8460806b082401a405780020b9ca3880ec806b017c02581bd0e62003400080350f9220fc02383350d9a000c00780a91f4a16ec2c58fcf08e2009c32f9628806b000442b87bb1c3a018c00d806f020e2e2c02c4033802a021c041820900020204179810b0362012c00183350f921eec03182a300ae02342d980332dfe31740524015800201f404d8015003b000400240158d1e012c000804d003a0e6c0138043013e11dc08c801501461f2c43780b30d06028441e8823006902ce23b86670d96003419740a3809a000400e839b0086005404f8119104e00d601a967c802b0004079801501fd028600591d50e4a037cab8409f800202d400a80be80fb0a44000809f073601f434780530085027e000809b800a01fe00081b080fb01fc03e40158b620052020c04b0082240401440418b66027c04d80a10b0e178401a85630af2032c02f86f5008247f2050c4ef0b1a16ec039409f809a02042d9883d0f8e02cc01f8098813757d499440778002041a03ac05f0e621a0c03a9455011606f405440758d061a1401396bb04d2266c23891d50096515487e8107092e05cc35693790fb61f7440788410946164427880f0807b00c428a401581460c5401e801b0056005401380b900d611dc277805f0bd24cdc4f7403d822e028c08c84ef0b66100c398803d01ca009c05895a8802b1cc42d9871f016a02b40148ca901e6028c8d784ef0362005402e80351c71005600e801480a7002c01e85b30e6202b40148ca90132028c0be8077036100f6015801b0b6602e42d780e5029201aa015c5af007a014c2f685b3001606ec02c80e50172031c01592bd11be022a015c5ed16964e14b6d802b0151014e01e85ed00a606c43988b4b270a0174b6d802b8056017a030c057024e01e2029c5ed0b6616bc00581bb257a1cc405a80ad01e6237c04c403d854a028c2d785b3007a014c398805880a7028c2d78111023100f60568111005100ee0848012806f1cc4045402da63e037a002c39f1abe002c3948021073e357c00593170b9a172c0168163000a027a016c39f07a628c417d88ff2ef207e2010c01b00be02dc0018d2a80131eac02f40078156020c6158050800b0e64aba8180800723e468c8003000e0014010812701810016001800111f2029c68c80f3020a0bcc0938209000a06d400482a2800b23e468c80070006049c06085b1000a15e401e8001014e03cc08282f30ac600dc046819f033a00ec2ee85bb005a20f48fa804a805b08243e387a5105e011c0168053294100ee104803720a2406c4f991bc800f000c00088f9014e34640798007020a025c0938063036a00263dc80ff0f8e2e2c01f8078800f000c47c8d19073e049c06980608007012c0538d1911f200e4094812301b600142bc8563000203cc01b8007015e008408282f3041200bc02b803f01421f243e580030f4e1eec413805505460a7406181eb013603540cb8754800f03cc01b8497004a00ec02f400591f2029c68c800101e600dc05b811f000e0364002837300ea0024030c00b07a605e40304075823e23e40538d19016e00040798037000e00141b9839f0013041c02f40059a32197c0024007816e047c003816702d64b1c2a4811303a25c742f040079a32000432f80a711f234641b980ff000203cc05b8009000e0e7ca8487c90f4e351401b80550456017a003c373014e23e468c80ff0002))) (q (ReplayFast.packedGroup 4 0x209c0048011000203cc014804b001e484c01880ca80231cc4004800100d60164072804b001e13bc01d8011002603dc9094013809613bc0028829104e1f3444280a9025a244c19a81b1010a0062008c6cb0062145441487cd054a0cba004c005009a00040d88015002604b4000801b24d61f243e5886d104e04644b187310022012cae3808b01ee030c1fa80910012009a00dc015013a1cc400cc209011500560008005009a02040088001013200a400280c501a2004c0968317002a49ac3e487c30f96571c3dd87d5104e032c01891e707ea0244013966d0786595200ac00104120262009c04d00fe000400280130052005400d801100ba031404c931f29ee012c01d87cb09de00c403388e6802b03ac02e80c51952001400c8ce30132012cae3803b00621be47db811f002a080493592670f9205b43dd81af011a03b4151401589de005440f80c307ea185423f85e322d2009a00ac7d52d2e595497683870bc6009c134816d0c2a528c97d401380020464002807f0e620044ae380a9011603dc01282a5000a02a4ae380130df2012c27780110116006401583f5002a080493587c32d2e178c0228610802b185423f85e3004e005443f402b8a2620a43e6803e804b006c05b80b100ce0952011c0010b6201ec04a804b195203a40be80dc8043) (q (ReplayFast.packedGroup 2 0x1e400780c90062008441487cd0026020c104801e800702dc00180110002002c007804b00120032001c011000200e40028003009600b4a9285bb184d004e00e80008023029c0004009800649bc3e5882709da00f2000c009052200040088029000a002c01140098012004400080f3013202dc10483350f96) (ReplayFast.packedGroup 0 0xb88f90096000400880070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39877 : (runProg 6 (evenMask 217) (s39877,get4 s39877 0) p39877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h64 h76 h80 h84 h90 h95 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s39877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7360,(R u1 Z3 1)⟩,⟨Z864,Z4716,Z864,Z864⟩,⟨Z1726,Z5623,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6733 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R Z7526 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5026,Z1058,Z1058⟩,⟨Z1898,Z5740,Z1898,Z1898⟩,⟨(R Z2771 u125 125),Z6841,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4318,(R Z7697 u95 95),(R (R Z386 u80 80) u104 104)⟩,⟨Z1222,Z5290,Z1222,Z1222⟩,⟨(R u121 Z2121 121),Z5982,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6939 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z628,(R (R Z4495 u100 100) u115 115),(R Z7826 u104 104),Z628⟩,⟨Z1461,Z5506,Z1461,Z1461⟩,⟨(R u76 Z2284 76),Z6354,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3443,(R Z7147 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7414 u80 80) u95 95),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4953,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),(R Z5653 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2625,Z6766,Z2625,Z2625⟩⟩,⟨⟨Z286,Z3899,(R Z7559 u104 104),Z286⟩,⟨(R (R Z1101 u30 30) u54 54),Z5214,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5775,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z6863,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u26 Z446 26),Z4371,(R Z7737 u95 95),(R u26 Z446 26)⟩,⟨(R u121 Z1276 121),(R Z5431 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z6050,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6994,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4545,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R Z5530 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),Z6494,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,Z7203,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7461 u80 80),(R u1 Z40 1)⟩,⟨(R u20 Z975 20),Z4976,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5674 u100 100),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u20 Z2676 20),Z6795,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z315 7),Z4086,Z7594,(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),Z5244,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),Z5805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6888,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4421 u100 100),Z7764,(R u76 Z520 76)⟩,⟨Z1359,(R Z5450 u100 100),Z1359,Z1359⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨Z3328,Z7056,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),(R Z4602 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5581,Z1614,Z1614⟩,⟨(R (R Z2425 u48 48) u63 63),Z6602,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3545,Z7270,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,Z7495,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z992 20),(R (R Z4997 u100 100) u115 115),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1832,(R (R Z5700 u100 100) u115 115),Z1832,Z1832⟩,⟨(R (R Z2718 u84 84) u100 100),Z6814,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R Z7623 u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u48 48),Z5835,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2962 121),(R Z6912 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4459,Z7800,(R u76 Z592 76)⟩,⟨(R u26 Z1395 26),(R Z5476 u115 115),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4684,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1689 65),(R Z5603 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6715,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3606,Z7310,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z7370,(R u1 Z7 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4922,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1734,Z5629,Z1734,Z1734⟩,⟨(R (R Z2586 u54 54) u58 58),Z6741,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R Z7532 u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z5034,Z1072,Z1072⟩,⟨Z1903,Z5748,Z1903,Z1903⟩,⟨Z2832,Z6847,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4331,(R Z7702 u95 95),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5305 u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3088 64),Z6947,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z641,(R Z4502 u100 100),Z641,Z641⟩,⟨(R (R Z1472 u30 30) u61 61),Z5512,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3451,Z7156,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7422 u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z924 20),Z4957,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1765,(R (R Z5658 u100 100) u115 115),Z1765,Z1765⟩,⟨Z2635,(R Z6774 u104 104),Z2635,Z2635⟩⟩,⟨⟨Z290,(R Z3955 u115 115),Z7570,Z290⟩,⟨Z1105,(R Z5223 u100 100),Z1105,Z1105⟩,⟨Z1955,(R Z5780 u115 115),Z1955,Z1955⟩,⟨(R u64 Z2883 64),Z6867,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4383,Z7742,(R u26 Z460 26)⟩,⟨(R Z1282 u90 90),Z5435,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2185,Z6074,Z2185,Z2185⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7007 u95 95),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z683,Z4555,Z683,Z683⟩,⟨Z1555,Z5545,Z1555,Z1555⟩,⟨(R u126 Z2380 126),Z6538,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z7213,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R Z7472 u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z979 20),Z4981,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1820,(R Z5678 u100 100),Z1820,Z1820⟩,⟨(R u20 Z2681 20),Z6800,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4102 u115 115),(R (R Z7600 u95 95) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5249 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),(R Z6892 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4427,(R (R Z7771 u95 95) u104 104),(R u76 Z526 76)⟩,⟨Z1370,Z5460,Z1370,Z1370⟩,⟨Z2223,Z6166,Z2223,Z2223⟩,⟨Z3341,Z7061,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u64 Z1625 64),(R Z5588 u100 100),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z6634 u104 104),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3568,(R Z7294 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,Z7500,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5007 u115 115),Z1023,Z1023⟩,⟨Z1836,Z5708,Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),Z6821,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4215,Z7645,(R u7 Z336 7)⟩,⟨(R u20 Z1183 20),Z5273,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2056 u48 48),Z5858,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6922,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4464,(R Z7808 u104 104),(R (R u76 Z597 76) u80 80)⟩,⟨(R u20 Z1403 20),(R Z5483 u115 115),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2250,(R Z6302 u80 80),Z2250,Z2250⟩,⟨Z3388,Z7097,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R Z4695 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5608,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6719,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7322,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z7381,(R u1 Z14 1)⟩,⟨(R u26 Z882 26),Z4927,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1744,Z5640,Z1744,Z1744⟩,⟨(R Z2607 u118 118),Z6751,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z264,Z3861,Z7542,Z264⟩,⟨Z1076,(R Z5049 u115 115),Z1076,Z1076⟩,⟨Z1921,Z5757,Z1921,Z1921⟩,⟨(R Z2849 u63 63),(R Z6852 u95 95),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,Z7708,(R u65 Z422 65)⟩,⟨(R Z1234 u84 84),Z5418,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨Z3117,Z6961,Z3117,Z3117⟩⟩,⟨⟨Z649,(R Z4506 u100 100),Z649,Z649⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5521 u100 100),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6386,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,(R Z7165 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7439 u80 80) u104 104),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z4962,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1773,(R Z5663 u100 100),Z1773,Z1773⟩,⟨Z2667,(R Z6783 u80 80),Z2667,Z2667⟩⟩,⟨⟨Z294,Z4064,(R Z7583 u104 104),Z294⟩,⟨Z1113,(R Z5235 u100 100),Z1113,Z1113⟩,⟨(R (R Z1971 u104 104) u118 118),Z5786,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2888,(R Z6875 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z479 76),Z4399,(R Z7749 u104 104),(R u76 Z479 76)⟩,⟨(R (R u26 Z1312 26) u58 58),Z5440,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7020,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4571 u115 115),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1565,(R Z5554 u115 115),Z1565,Z1565⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6554,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3524,Z7225,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R (R Z7481 u80 80) u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z983 20),Z4987,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1824,(R Z5684 u100 100),Z1824,Z1824⟩,⟨(R u20 Z2685 20),Z6806,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4112,Z7606,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5254 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5824,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R Z6896 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4439,(R (R Z7777 u95 95) u104 104),(R u76 Z574 76)⟩,⟨Z1387,Z5465,Z1387,Z1387⟩,⟨Z2232,Z6194,Z2232,Z2232⟩,⟨Z3355,(R Z7069 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4636,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z5593 u100 100) u115 115),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2440,Z6666,Z2440,Z2440⟩,⟨Z3574,(R Z7299 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3809,(R Z7513 u95 95),Z141⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨Z2757,(R Z6830 u95 95),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),(R Z4236 u115 115),Z7665,(R u7 Z340 7)⟩,⟨(R u20 Z1194 20),Z5279,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R Z6927 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z605,(R Z4475 u100 100),Z7815,Z605⟩,⟨(R u20 Z1412 20),(R Z5494 u115 115),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u112 Z2269 112),(R Z6322 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3415,Z7103,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),(R Z4701 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5613,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7345,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R Z7404 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4933,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1757,(R Z5645 u115 115),Z1757,Z1757⟩,⟨Z2618,Z6757,Z2618,Z2618⟩⟩,⟨⟨Z268,Z3866,Z7548,Z268⟩,⟨Z1088,Z5209,Z1088,Z1088⟩,⟨Z1925,Z5764,Z1925,Z1925⟩,⟨Z2854,Z6859,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z430 65),Z4360,Z7716,(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5425,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6034,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3123 u128 128),(R Z6987 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z653,Z4531,Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z5526 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6410,Z2332,Z2332⟩,⟨Z3471,(R (R Z7193 u80 80) u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7449 u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z971 20),Z4968,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1790,(R Z5668 u100 100),Z1790,Z1790⟩,⟨Z2672,(R (R Z6788 u80 80) u104 104),Z2672,Z2672⟩⟩,⟨⟨Z298,(R Z4076 u100 100),Z7590,Z298⟩,⟨(R Z1124 u118 118),Z5239,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1975 u118 118),Z5794,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2911,Z6884,Z2911,Z2911⟩⟩,⟨⟨(R Z514 u12 12),Z4411,(R Z7754 u104 104),(R Z514 u12 12)⟩,⟨Z1346,(R Z5445 u100 100),Z1346,Z1346⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨Z3321,Z7039,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u80 80),Z4583,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1579 u63 63),Z5564,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2394 126),(R Z6570 u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3530,Z7255,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,Z7491,(R u65 Z69 65)⟩,⟨(R u20 Z987 20),(R Z4992 u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1828,(R Z5695 u100 100),Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u115 115),Z6810,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩⟩,⟨⟨(R u71 Z328 71),Z4116,Z7612,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5263 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z5829 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4451 u115 115),(R Z7792 u95 95),(R u76 Z582 76)⟩,⟨Z1391,Z5470,Z1391,Z1391⟩,⟨Z2236,(R Z6214 u104 104),Z2236,Z2236⟩,⟨Z3375,(R Z7074 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z779 u12 12),Z4644,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6686 u104 104),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3593,(R Z7303 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3825,Z7518,(R (R Z190 u84 84) u100 100)⟩,⟨Z1049,Z5019,Z1049,Z1049⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6834 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4246,Z7689,(R u7 Z344 7)⟩,⟨Z1206,Z5283,Z1206,Z1206⟩,⟨(R u121 Z2112 121),Z5966,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R Z6934 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R Z4480 u100 100),Z7822,Z620⟩,⟨(R u76 Z1439 76),(R Z5500 u115 115),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6338 u80 80),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3427,Z7129,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),Z4712,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,Z5619,Z1714,Z1714⟩,⟨Z2560,Z6729,Z2560,Z2560⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7361,(R u1 Z4 1)⟩,⟨(R u26 (R u20 Z866 20) 26),Z4721,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1729,Z5626,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6735,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,Z7527,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z5027,Z1064,Z1064⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨Z2825,Z6842,Z2825,Z2825⟩⟩,⟨⟨Z387,Z4319,(R Z7698 u95 95),Z387⟩,⟨Z1223,(R Z5298 u115 115),Z1223,Z1223⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6941 u80 80) u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z631,(R (R Z4496 u100 100) u115 115),Z7828,Z631⟩,⟨Z1464,(R Z5509 u100 100),Z1464,Z1464⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6358,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3445,Z7149,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7416 u80 80),(R u65 Z25 65)⟩,⟨Z917,(R Z4954 u100 100),Z917,Z917⟩,⟨(R Z1762 u100 100),(R Z5654 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2626,Z6771,Z2626,Z2626⟩⟩,⟨⟨Z287,Z3923,Z7567,Z287⟩,⟨(R (R Z1102 u30 30) u54 54),Z5216,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5776,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),(R Z6864 u104 104),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u26 Z450 26),Z4372,(R Z7739 u95 95),(R u26 Z450 26)⟩,⟨(R u121 Z1277 121),Z5432,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6054,Z2177,Z2177⟩,⟨(R u127 Z3254 127),Z6995,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4547,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5532,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),Z6502,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,Z7205,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z7463 u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),Z4977,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5675 u100 100) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2678,Z6796,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z316 7),Z4091,Z7595,(R u7 Z316 7)⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5807 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6889,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4422 u100 100),Z7766,(R u76 Z522 76)⟩,⟨Z1363,(R Z5451 u100 100),Z1363,Z1363⟩,⟨Z2217,Z6146,Z2217,Z2217⟩,⟨Z3335,Z7058,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R Z4603 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1615 64),Z5582,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6610 u104 104),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3563,(R Z7273 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R Z7496 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z994 20),(R Z4998 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1833,(R Z5702 u100 100),Z1833,Z1833⟩,⟨Z2719,Z6816,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z4204,(R Z7625 u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z5269,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z5854 u115 115),Z2053,Z2053⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4460,Z7801,(R (R u76 Z593 76) u80 80)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5477,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2242,Z6266,Z2242,Z2242⟩,⟨Z3384,Z7088,Z3384,Z3384⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4685,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u65 Z1692 65),Z5604,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6716 u80 80),Z2507,Z2507⟩,⟨Z3608,(R Z7311 u95 95),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7372 u104 104),(R u1 Z9 1)⟩,⟨(R u20 Z877 20),Z4924,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1735,Z5630,Z1735,Z1735⟩,⟨Z2589,(R Z6743 u104 104),Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R Z7537 u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,Z5044,Z1073,Z1073⟩,⟨Z1905,Z5750,Z1905,Z1905⟩,⟨Z2837,(R Z6848 u95 95),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z415 65),Z4339,Z7705,(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),Z5307,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2131,Z6002,Z2131,Z2131⟩,⟨(R u64 Z3089 64),(R Z6950 u95 95),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z644,(R Z4503 u100 100),Z644,Z644⟩,⟨Z1481,Z5517,Z1481,Z1481⟩,⟨(R (R Z2316 u46 46) u61 61),Z6374,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3452,(R Z7158 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7427 u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z4958,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1767,(R Z5659 u100 100),Z1767,Z1767⟩,⟨Z2637,(R Z6779 u80 80),Z2637,Z2637⟩⟩,⟨⟨Z291,Z4055,Z7578,Z291⟩,⟨Z1107,Z5229,Z1107,Z1107⟩,⟨Z1957,(R Z5781 u115 115),Z1957,Z1957⟩,⟨Z2884,Z6868,Z2884,Z2884⟩⟩,⟨⟨(R Z462 u12 12),Z4384,(R Z7743 u104 104),(R Z462 u12 12)⟩,⟨(R u26 Z1302 26),Z5437,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7009,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z686,Z4559,Z686,Z686⟩,⟨Z1556,Z5548,Z1556,Z1556⟩,⟨(R u126 Z2382 126),Z6542,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z7217,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7473 u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),Z4982,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1821,(R Z5681 u100 100),Z1821,Z1821⟩,⟨(R u20 Z2682 20),(R Z6801 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4104 u115 115),(R Z7602 u95 95),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5250 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6893,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4428,(R Z7772 u95 95),(R u76 Z529 76)⟩,⟨Z1375,Z5461,Z1375,Z1375⟩,⟨Z2224,(R Z6174 u80 80),Z2224,Z2224⟩,⟨Z3351,(R Z7063 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z4616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u64 Z1626 64),(R Z5589 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6646,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3569,(R Z7295 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,Z7502,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5010,Z1025,Z1025⟩,⟨Z1837,Z5709,Z1837,Z1837⟩,⟨(R (R Z2743 u54 54) u61 61),Z6822,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,Z7646,(R u7 Z337 7)⟩,⟨(R u20 Z1187 20),Z5274,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6923 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4469 u100 100),(R Z7809 u104 104),(R (R u76 Z598 76) u80 80)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5484,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2256,(R Z6310 u80 80),Z2256,Z2256⟩,⟨Z3390,Z7099,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R Z4696 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5609,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),Z6720,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,Z7325,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,Z7386,(R u1 Z16 1)⟩,⟨Z897,Z4928,Z897,Z897⟩,⟨Z1746,Z5641,Z1746,Z1746⟩,⟨(R Z2608 u118 118),Z6753,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z265,Z3862,Z7544,Z265⟩,⟨Z1077,Z5051,Z1077,Z1077⟩,⟨Z1922,Z5758,Z1922,Z1922⟩,⟨(R Z2850 u63 63),(R Z6853 u95 95),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4354,Z7712,(R u65 Z424 65)⟩,⟨Z1235,(R Z5419 u100 100),Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6022,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3118 u128 128),Z6964,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z650,(R Z4507 u100 100),Z650,Z650⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5522 u100 100),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2323,Z6390,Z2323,Z2323⟩,⟨Z3458,(R Z7173 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7440 u80 80),(R u65 Z33 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z4963,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1779,(R Z5664 u100 100),Z1779,Z1779⟩,⟨Z2668,(R (R Z6784 u80 80) u95 95),Z2668,Z2668⟩⟩,⟨⟨Z295,Z4068,Z7586,Z295⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z5790,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2897,(R Z6876 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z481 76),(R Z4403 u115 115),Z7750,(R u76 Z481 76)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z5441,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2194,Z6098,Z2194,Z2194⟩,⟨Z3317,Z7023,Z3317,Z3317⟩⟩,⟨⟨(R Z701 u80 80),Z4575,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1574,Z5556,Z1574,Z1574⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6558,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3525,Z7241,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R Z7484 u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z984 20),Z4988,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1825,(R Z5685 u100 100),Z1825,Z1825⟩,⟨(R u20 Z2686 20),Z6807,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4113,(R Z7607 u104 104),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5255 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5825,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z6897,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4440,(R Z7778 u95 95),(R u76 Z576 76)⟩,⟨(R Z1388 u95 95),Z5467,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2233,(R Z6198 u95 95),Z2233,Z2233⟩,⟨Z3359,(R Z7070 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z4639,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z5594 u100 100),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R u127 Z2444 127),(R Z6674 u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3579,(R Z7300 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3818,Z7515,(R u20 Z160 20)⟩,⟨Z1041,(R Z5016 u115 115),Z1041,Z1041⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨Z2758,Z6831,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),Z4239,Z7667,(R u7 Z341 7)⟩,⟨(R u20 Z1195 20),(R Z5280 u115 115),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2097 57),Z5954,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3022 57),Z6928,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R Z4476 u100 100),Z7817,Z609⟩,⟨(R u76 Z1426 76),Z5496,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2271,(R Z6326 u80 80),Z2271,Z2271⟩,⟨Z3422,Z7105,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),(R Z4702 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5614,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6725,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7346,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R (R Z7406 u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),Z4934,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,Z5647,Z1758,Z1758⟩,⟨Z2619,(R Z6759 u104 104),Z2619,Z2619⟩⟩,⟨⟨Z269,Z3868,Z7550,Z269⟩,⟨(R Z1097 u30 30),(R Z5210 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,Z5765,Z1928,Z1928⟩,⟨Z2855,Z6860,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z431 65),Z4362,Z7721,(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5427,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6038,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6988,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4535 u115 115),Z654,Z654⟩,⟨(R u126 Z1535 126),(R (R Z5527 u100 100) u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3472,(R Z7195 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7451 u80 80),(R u1 Z37 1)⟩,⟨(R u20 Z972 20),Z4973,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1791,(R Z5669 u100 100),Z1791,Z1791⟩,⟨(R u20 Z2673 20),(R Z6790 u80 80),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4080,Z7591,(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),Z5241,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5802 u115 115),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6885,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4412,Z7757,(R Z515 u12 12)⟩,⟨Z1349,(R Z5446 u100 100),Z1349,Z1349⟩,⟨Z2206,Z6122,Z2206,Z2206⟩,⟨Z3323,Z7045,Z3323,Z3323⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨Z1606,Z5574,Z1606,Z1606⟩,⟨Z2401,(R Z6574 u95 95),Z2401,Z2401⟩,⟨Z3531,Z7256,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R Z7492 u95 95),(R u65 Z70 65)⟩,⟨(R u20 Z988 20),(R Z4993 u100 100),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1829,(R Z5696 u100 100),Z1829,Z1829⟩,⟨(R (R (R Z2715 u84 84) u100 100) u115 115),Z6811,(R (R (R Z2715 u84 84) u100 100) u115 115),(R (R (R Z2715 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R Z7613 u104 104),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5264,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5830 u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6901,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4452 u115 115),Z7797,(R u76 Z586 76)⟩,⟨(R Z1392 u95 95),Z5471,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2237,Z6226,Z2237,Z2237⟩,⟨Z3376,(R Z7075 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4676 u115 115),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1663 1),Z5599,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6694,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3594,Z7307,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z7520,Z194⟩,⟨Z1051,Z5021,Z1051,Z1051⟩,⟨Z1894,(R Z5727 u115 115),Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),Z6837,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4247,Z7690,(R u71 Z361 71)⟩,⟨Z1210,(R Z5287 u115 115),Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z5970 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6936 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z621,(R Z4484 u100 100),(R Z7823 u104 104),Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5501 u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2278 76),(R Z6342 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3428,Z7135,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),Z4713,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,(R Z5620 u115 115),Z1718,Z1718⟩,⟨Z2563,Z6730,Z2563,Z2563⟩,⟨Z3645,Z7355,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7363 u95 95),(R u1 Z5 1)⟩,⟨(R u20 Z868 20),Z4723,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1731,(R Z5627 u115 115),Z1731,Z1731⟩,⟨(R Z2584 u58 58),(R Z6739 u95 95),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,Z7529,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R Z5031 u115 115),Z1067,Z1067⟩,⟨Z1900,(R Z5744 u115 115),Z1900,Z1900⟩,⟨Z2826,(R Z6843 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R Z4322 u100 100),(R (R Z7700 u95 95) u104 104),(R u1 Z389 1)⟩,⟨Z1224,Z5300,Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z6942 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z635,(R Z4500 u100 100),(R Z7834 u104 104),Z635⟩,⟨(R (R Z1469 u30 30) u61 61),Z5510,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z6362,Z2295,Z2295⟩,⟨Z3446,(R Z7153 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R (R Z7418 u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z921 20),Z4955,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1763,(R Z5655 u100 100),Z1763,Z1763⟩,⟨Z2632,Z6772,Z2632,Z2632⟩⟩,⟨⟨Z288,Z3931,Z7568,Z288⟩,⟨Z1103,Z5219,Z1103,Z1103⟩,⟨(R (R Z1949 u46 46) u54 54),Z5777,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u115 115),Z6865,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4376 u100 100),(R Z7740 u95 95),(R u26 Z457 26)⟩,⟨(R u121 Z1279 121),Z5433,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6996 u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4548,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),Z5540,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2346 u125 125),Z6526,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3510,Z7207,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7468 u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z977 20),(R Z4979 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1817 u115 115),(R Z5676 u100 100),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u20 Z2679 20),(R Z6797 u95 95),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4092,Z7596,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5247 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5808 u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z6890,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4423 u100 100),Z7768,(R u76 Z523 76)⟩,⟨Z1365,(R Z5452 u100 100),Z1365,Z1365⟩,⟨Z2220,(R Z6150 u104 104),Z2220,Z2220⟩,⟨Z3337,(R Z7059 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4608,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1616 64),Z5584,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 Z2428 112),Z6614,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,(R Z7285 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,Z7497,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z995 20),(R Z4999 u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1834,(R Z5703 u100 100),Z1834,Z1834⟩,⟨Z2735,Z6817,Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4208 u100 100),Z7630,Z334⟩,⟨(R Z1177 u95 95),Z5271,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2054 u48 48),(R Z5855 u115 115),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6919,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4462,(R Z7803 u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨(R u26 Z1398 26),Z5479,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2244,(R Z6274 u104 104),Z2244,Z2244⟩,⟨Z3385,(R Z7090 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z811,Z4687,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5605,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6717,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7318,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,Z7375,(R u1 Z11 1)⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z4925 u100 100),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1738,(R Z5638 u115 115),Z1738,Z1738⟩,⟨Z2590,Z6748,Z2590,Z2590⟩⟩,⟨⟨Z247,Z3858,Z7539,Z247⟩,⟨Z1074,Z5045,Z1074,Z1074⟩,⟨Z1919,Z5753,Z1919,Z1919⟩,⟨Z2838,(R Z6849 u95 95),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),Z4340,Z7706,(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),Z5308,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R Z3095 u58 58),Z6953,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z646,(R Z4504 u100 100),Z646,Z646⟩,⟨Z1490,Z5518,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z6378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z7159,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R Z7437 u80 80),(R u65 Z30 65)⟩,⟨Z928,Z4960,Z928,Z928⟩,⟨Z1768,(R Z5660 u100 100),Z1768,Z1768⟩,⟨Z2638,(R Z6780 u80 80),Z2638,Z2638⟩⟩,⟨⟨Z292,Z4056,(R Z7579 u95 95),Z292⟩,⟨Z1108,Z5232,Z1108,Z1108⟩,⟨Z1959,Z5783,Z1959,Z1959⟩,⟨(R u64 Z2886 64),(R Z6869 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4388,Z7746,(R u76 Z467 76)⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z5438 u115 115),(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨Z2188,(R Z6082 u104 104),Z2188,Z2188⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7017 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z695,Z4567,Z695,Z695⟩,⟨Z1558,Z5549,Z1558,Z1558⟩,⟨(R u126 Z2384 126),Z6546,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,Z7220,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R (R Z7474 u80 80) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z981 20),Z4985,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1822,(R (R Z5682 u100 100) u115 115),Z1822,Z1822⟩,⟨Z2683,Z6802,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),Z4108,(R Z7604 u95 95),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5252 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,Z4431,(R Z7774 u95 95),Z535⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨Z2226,Z6178,Z2226,Z2226⟩,⟨Z3352,Z7064,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R Z5590 u100 100),Z1643,Z1643⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6650,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3570,(R Z7297 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R Z7503 u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z5012,Z1028,Z1028⟩,⟨Z1838,(R Z5712 u115 115),Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6824 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,Z7650,(R u7 Z338 7)⟩,⟨Z1191,Z5275,Z1191,Z1191⟩,⟨(R u57 Z2086 57),(R Z5864 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4473 u100 100),(R Z7810 u104 104),Z599⟩,⟨(R u26 Z1407 26),Z5485,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z6314 u80 80) u95 95),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),(R Z4699 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5611,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6721,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,Z7331,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7390 u104 104),(R u1 Z18 1)⟩,⟨Z909,Z4931,Z909,Z909⟩,⟨Z1755,(R Z5643 u115 115),Z1755,Z1755⟩,⟨(R Z2611 u118 118),Z6754,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z266,Z3863,Z7546,Z266⟩,⟨Z1079,Z5052,Z1079,Z1079⟩,⟨Z1923,Z5759,Z1923,Z1923⟩,⟨(R Z2851 u63 63),Z6856,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R Z7713 u104 104),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5421,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6026,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3119 u128 128),Z6972,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z651,(R Z4508 u100 100),Z651,Z651⟩,⟨(R Z1498 u125 125),(R Z5523 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨Z3469,Z7174,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R (R Z7444 u80 80) u95 95),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z4964,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1787,(R Z5666 u100 100),Z1787,Z1787⟩,⟨Z2669,(R Z6785 u80 80),Z2669,Z2669⟩⟩,⟨⟨Z296,Z4071,(R Z7588 u95 95),Z296⟩,⟨Z1116,Z5237,Z1116,Z1116⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5791 u115 115),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u64 Z2898 64),(R Z6877 u104 104),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4404 u115 115),Z7752,(R Z491 u90 90)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),(R Z5443 u100 100),(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨Z3318,(R Z7027 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z702 u80 80),Z4579,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1577 u63 63),Z5557,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2391 126),Z6562,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,(R Z7248 u95 95),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,Z7489,(R u65 Z67 65)⟩,⟨(R u20 Z985 20),Z4989,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1826,(R (R Z5693 u100 100) u115 115),Z1826,Z1826⟩,⟨Z2703,Z6808,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z326 71),Z4114,Z7608,(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5256 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6898,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4447,(R Z7780 u95 95),(R u76 Z580 76)⟩,⟨(R Z1389 u95 95),(R Z5468 u115 115),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2234,Z6202,Z2234,Z2234⟩,⟨Z3372,(R Z7072 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4640,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z5595 u100 100),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R u127 Z2446 127),(R Z6678 u104 104),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3589,(R Z7301 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,Z7516,(R Z163 u12 12)⟩,⟨Z1044,Z5017,Z1044,Z1044⟩,⟨Z1876,Z5717,Z1876,Z1876⟩,⟨Z2761,Z6832,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z4243,(R Z7668 u104 104),(R u7 Z342 7)⟩,⟨Z1197,Z5281,Z1197,Z1197⟩,⟨(R u57 Z2100 57),Z5958,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3032 57),(R Z6932 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,(R Z4477 u100 100),(R Z7818 u104 104),Z615⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨(R u76 Z2272 76),(R (R Z6330 u80 80) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3424,Z7111,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z4703 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R Z6726 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,Z7347,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7409 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4935,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1759 u100 100),Z5648,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩⟩,⟨⟨Z270,Z3875,Z7555,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),Z5212,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R u127 Z2859 127),Z6861,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z436,Z4363,(R Z7725 u104 104),Z436⟩,⟨(R u57 Z1248 57),Z5428,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,(R Z6042 u80 80),Z2164,Z2164⟩,⟨(R u126 Z3206 126),(R Z6992 u95 95),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,Z4540,Z657,Z657⟩,⟨(R u126 Z1536 126),(R Z5528 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,Z6442,Z2336,Z2336⟩,⟨Z3475,(R Z7200 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7454 u80 80) u95 95),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z4974 u115 115),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1813 u100 100),(R Z5670 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2674,(R Z6791 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),Z4082,(R Z7592 u104 104),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),(R Z5242 u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,Z5803,Z1977,Z1977⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6886 u80 80),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4415,(R Z7761 u104 104),(R Z518 u12 12)⟩,⟨Z1352,(R Z5448 u100 100),Z1352,Z1352⟩,⟨Z2207,Z6130,Z2207,Z2207⟩,⟨Z3324,Z7054,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),Z4599,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,Z5575,Z1611,Z1611⟩,⟨Z2412,(R (R Z6582 u95 95) u104 104),Z2412,Z2412⟩,⟨Z3533,Z7265,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7493,(R u65 Z71 65)⟩,⟨(R u20 Z989 20),(R Z4994 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1830,(R (R Z5698 u100 100) u115 115),Z1830,Z1830⟩,⟨(R (R (R Z2716 u84 84) u100 100) u115 115),Z6812,(R (R (R Z2716 u84 84) u100 100) u115 115),(R (R (R Z2716 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z330 71),Z4196,Z7614,(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5265,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5832,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6903,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4455,(R Z7798 u104 104),(R u76 Z587 76)⟩,⟨(R Z1393 u95 95),Z5473,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2238,Z6230,Z2238,Z2238⟩,⟨Z3378,(R (R Z7077 u80 80) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4679,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),Z5600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6710,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3595,Z7308,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7523,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z5023,Z1053,Z1053⟩,⟨Z1895,Z5730,Z1895,Z1895⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6839 u95 95),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,Z7693,(R u71 Z363 71)⟩,⟨Z1212,Z5288,Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R (R Z6937 u80 80) u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,(R Z4490 u100 100),(R Z7824 u104 104),Z625⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,⟨(R u112 Z2280 112),(R Z6346 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3430,Z7145,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z856 65),Z4714,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z5621,Z1723,Z1723⟩,⟨Z2570,Z6731,Z2570,Z2570⟩,⟨Z3647,Z7356,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7366 u95 95),(R u1 Z6 1)⟩,⟨(R u26 Z873 26),Z4724,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1732,Z5628,Z1732,Z1732⟩,⟨(R (R Z2585 u54 54) u58 58),Z6740,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,Z7530,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5033,Z1070,Z1070⟩,⟨Z1902,(R Z5745 u115 115),Z1902,Z1902⟩,⟨Z2829,Z6846,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R Z7701 u95 95),(R u1 Z392 1)⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨(R u121 Z2126 121),(R Z5994 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6946,Z3071,Z3071⟩⟩,⟨⟨Z637,(R Z4501 u100 100),(R Z7844 u104 104),Z637⟩,⟨(R (R Z1470 u30 30) u61 61),Z5511,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R Z6366 u95 95),Z2310,Z2310⟩,⟨Z3449,Z7154,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R Z7421 u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z4956,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1764 u100 100),(R Z5657 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2634,Z6773,Z2634,Z2634⟩⟩,⟨⟨Z289,Z3939,(R Z7569 u95 95),Z289⟩,⟨Z1104,Z5220,Z1104,Z1104⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5779 u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,Z6866,Z2878,Z2878⟩⟩,⟨⟨(R u26 Z459 26),Z4380,Z7741,(R u26 Z459 26)⟩,⟨(R u121 Z1280 121),Z5434,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z6070,Z2183,Z2183⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z6999,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4554,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,Z5543,Z1554,Z1554⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6534 u95 95),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3512,(R Z7210 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R (R Z7469 u80 80) u104 104),(R u1 Z43 1)⟩,⟨(R u20 Z978 20),Z4980,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1819,(R Z5677 u100 100),Z1819,Z1819⟩,⟨Z2680,Z6799,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),Z4099,(R Z7598 u95 95),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5248 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5809 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6891,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4424 u100 100),(R Z7769 u95 95),(R u76 Z525 76)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨Z2222,Z6162,Z2222,Z2222⟩,⟨Z3339,Z7060,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),Z4614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1623,(R Z5587 u100 100),Z1623,Z1623⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6622,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3566,(R Z7293 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,Z7499,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z996 20),(R Z5000 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1835,(R Z5705 u100 100),Z1835,Z1835⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6820 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4212,(R Z7643 u95 95),(R u7 Z335 7)⟩,⟨Z1182,(R Z5272 u115 115),Z1182,Z1182⟩,⟨(R Z2055 u48 48),Z5857,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4463,Z7806,(R (R u76 Z595 76) u80 80)⟩,⟨(R u20 Z1399 20),Z5482,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2245,(R Z6294 u80 80),Z2245,Z2245⟩,⟨Z3386,Z7093,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5606,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6718,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7321,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7378 u104 104),(R u1 Z12 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4926,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1743,Z5639,Z1743,Z1743⟩,⟨Z2602,Z6750,Z2602,Z2602⟩⟩,⟨⟨Z262,Z3859,(R Z7541 u104 104),Z262⟩,⟨Z1075,(R Z5048 u115 115),Z1075,Z1075⟩,⟨Z1920,Z5755,Z1920,Z1920⟩,⟨Z2848,(R (R Z6851 u95 95) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R Z7707 u104 104),(R u65 Z421 65)⟩,⟨(R Z1233 u84 84),Z5310,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2145,(R Z6010 u104 104),Z2145,Z2145⟩,⟨Z3106,Z6957,Z3106,Z3106⟩⟩,⟨⟨Z647,(R Z4505 u100 100),Z647,Z647⟩,⟨(R (R Z1495 u95 95) u125 125),Z5519,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3455,(R Z7163 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7438 u80 80),(R u65 Z31 65)⟩,⟨Z943,(R Z4961 u115 115),Z943,Z943⟩,⟨Z1770,(R Z5661 u100 100),Z1770,Z1770⟩,⟨Z2666,(R Z6782 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z293,Z4063,Z7581,Z293⟩,⟨Z1110,Z5233,Z1110,Z1110⟩,⟨Z1968,Z5784,Z1968,Z1968⟩,⟨(R u64 Z2887 64),(R Z6874 u104 104),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4391,Z7748,(R u76 Z470 76)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),Z5439,(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7018,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4570 u115 115),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1564,Z5553,Z1564,Z1564⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6550 u104 104),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3522,(R Z7222 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R Z7479 u80 80) u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z982 20),(R Z4986 u115 115),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1823,(R Z5683 u100 100),Z1823,Z1823⟩,⟨(R u20 Z2684 20),Z6804,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4111,Z7605,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5253 u100 100) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5823 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6895,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4436,(R Z7776 u95 95),Z545⟩,⟨Z1381,Z5464,Z1381,Z1381⟩,⟨Z2228,Z6186,Z2228,Z2228⟩,⟨Z3353,(R Z7068 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4631 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5592 u100 100),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u127 Z2439 127),(R Z6654 u104 104),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3572,(R (R Z7298 u80 80) u95 95),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,Z7512,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5013,Z1032,Z1032⟩,⟨Z1839,Z5713,Z1839,Z1839⟩,⟨(R Z2745 u61 61),Z6829,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4235 u115 115),Z7661,(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),Z5277,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),(R Z5866 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,(R Z4474 u100 100),Z7813,Z602⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5486,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6318 u80 80),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3413,(R Z7102 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R Z4700 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5612 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6723,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7333,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7399 u80 80),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4932 u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1756,(R Z5644 u115 115),Z1756,Z1756⟩,⟨(R Z2612 u118 118),Z6756,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z267,Z3864,(R Z7547 u104 104),Z267⟩,⟨Z1082,Z5054,Z1082,Z1082⟩,⟨Z1924,(R Z5763 u115 115),Z1924,Z1924⟩,⟨(R u127 Z2853 127),(R Z6858 u104 104),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4359,Z7714,(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5423,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2160 u58 58),Z6030,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3120 u128 128),Z6976,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z652,Z4524,Z652,Z652⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5524 u100 100),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨Z3470,(R Z7179 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R Z7446 u80 80),Z35⟩,⟨(R Z969 u115 115),(R Z4967 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1788,(R (R Z5667 u100 100) u115 115),Z1788,Z1788⟩,⟨(R u20 Z2670 20),(R Z6786 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z297,(R Z4074 u100 100),Z7589,Z297⟩,⟨Z1119,Z5238,Z1119,Z1119⟩,⟨(R (R Z1974 u104 104) u118 118),Z5793,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2901 u54 54),Z6879,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z493,Z4407,Z7753,Z493⟩,⟨Z1341,(R Z5444 u100 100),Z1341,Z1341⟩,⟨Z2198,(R Z6110 u80 80),Z2198,Z2198⟩,⟨Z3319,Z7037,Z3319,Z3319⟩⟩,⟨⟨Z703,Z4580,Z703,Z703⟩,⟨(R Z1578 u63 63),Z5563,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2393 126),Z6566,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,Z7249,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,Z7490,(R u65 Z68 65)⟩,⟨(R u20 Z986 20),(R Z4991 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1827,(R Z5694 u100 100),Z1827,Z1827⟩,⟨(R (R Z2713 u100 100) u115 115),(R Z6809 u95 95),(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z327 71),Z4115,Z7610,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5828 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6899,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4448,(R (R Z7787 u95 95) u104 104),(R u76 Z581 76)⟩,⟨(R Z1390 u95 95),Z5469,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2235,Z6206,Z2235,Z2235⟩,⟨Z3373,(R (R Z7073 u80 80) u95 95),Z3373,Z3373⟩⟩,⟨⟨Z761,Z4643,Z761,Z761⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5596 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u112 Z2481 112),(R Z6682 u104 104),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3591,(R (R Z7302 u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3824,(R Z7517 u104 104),(R u76 Z178 76)⟩,⟨Z1046,Z5018,Z1046,Z1046⟩,⟨Z1879,(R Z5720 u115 115),Z1879,Z1879⟩,⟨Z2764,Z6833,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),Z4245,Z7672,(R u7 Z343 7)⟩,⟨(R u20 Z1200 20),Z5282,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2102 57),Z5962,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R Z6933 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z618,(R Z4478 u100 100),Z7820,Z618⟩,⟨(R u76 Z1430 76),(R Z5499 u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2274 112),(R Z6334 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3425,Z7124,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R Z4704 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,Z5617,Z1713,Z1713⟩,⟨(R Z2556 u115 115),Z6728,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3642,(R Z7353 u95 95),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7413 u80 80),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z4952,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1760 u100 100),Z5650,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2623,(R Z6764 u80 80),Z2623,Z2623⟩⟩,⟨⟨Z285,Z3881,(R Z7557 u104 104),Z285⟩,⟨(R (R Z1100 u30 30) u54 54),Z5213,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1937,(R Z5774 u115 115),Z1937,Z1937⟩,⟨(R u127 Z2860 127),Z6862,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z440,Z4364,(R Z7734 u95 95),Z440⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z6993,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,Z4544,Z663,Z663⟩,⟨(R u126 Z1541 126),(R Z5529 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6454,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3501,Z7202,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7457 u80 80) u95 95),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z4975,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5672 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u20 Z2675 20),Z6793,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z314 7),Z4083,Z7593,(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),Z5243,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z5804,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6887,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z519,Z4416,(R Z7762 u104 104),Z519⟩,⟨Z1358,(R (R Z5449 u100 100) u115 115),Z1358,Z1358⟩,⟨Z2209,(R Z6134 u95 95),Z2209,Z2209⟩,⟨Z3327,Z7055,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),Z4600,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,(R Z5579 u115 115),Z1612,Z1612⟩,⟨(R Z2423 u48 48),(R Z6594 u95 95),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3534,(R Z7267 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z7494,Z88⟩,⟨(R u20 Z990 20),(R Z4996 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1831,(R (R Z5699 u100 100) u115 115),Z1831,Z1831⟩,⟨(R (R (R Z2717 u84 84) u100 100) u115 115),(R Z6813 u104 104),(R (R (R Z2717 u84 84) u100 100) u115 115),(R (R (R Z2717 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z331 71),Z4200,Z7616,(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z5833,Z2042,Z2042⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4456,Z7799,(R u76 Z588 76)⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨Z2239,(R Z6234 u80 80),Z2239,Z2239⟩,⟨Z3380,(R Z7078 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z782 u48 48),Z4683,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1672 1),Z5602,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6713,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3596,Z7309,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7524,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5024 u115 115),Z1056,Z1056⟩,⟨Z1897,(R Z5738 u115 115),Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),Z6840,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4316,Z7695,(R u71 Z366 71)⟩,⟨Z1217,Z5289,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6938 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z626,(R (R Z4494 u100 100) u115 115),(R Z7825 u104 104),Z626⟩,⟨Z1459,Z5504,Z1459,Z1459⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6350,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3441,Z7146,Z3441,Z3441⟩⟩,⟨⟨Z859,Z4715,Z859,Z859⟩,⟨Z1724,Z5622,Z1724,Z1724⟩,⟨Z2576,Z6732,Z2576,Z2576⟩,⟨Z3649,(R Z7357 u104 104),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39877 ok39877)
