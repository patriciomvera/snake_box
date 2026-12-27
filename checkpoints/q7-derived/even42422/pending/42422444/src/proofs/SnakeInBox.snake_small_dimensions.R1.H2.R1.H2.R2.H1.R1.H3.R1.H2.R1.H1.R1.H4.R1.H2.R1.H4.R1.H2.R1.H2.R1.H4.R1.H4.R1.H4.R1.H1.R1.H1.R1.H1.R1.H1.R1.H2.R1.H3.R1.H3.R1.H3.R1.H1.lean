import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s23360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301927012) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1026940568519524438) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 828753601236353050) (lf 16040911023) (lf 16040911023))) (node (node (lf 352267) (lf 94561490010123) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 8412697168098940895260) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 666607517949919240) (lf 6375989319) (lf 6375989319)) (node (lf 17181884606) (lf 7969930279830390702118) (lf 17181884606) (lf 17181884606))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 936849886690279432) (lf 120410617757850) (lf 120410617757850)) (lf 3391797)) (node (node (lf 846763051944411276) (lf 1053962166686400523) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 1116992771199778870) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846534) (lf 7674737324360576057356) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3285391))) (node (node (node (lf 1597575) (lf 85771235524636) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 119860189937736) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 8634103170363527299168) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7674755346455666966554) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 1053936880133685292) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 1026920777309929512) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 6051225685288554807304) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 7674737344151785357360) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1035933474257109003) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 1008906378532012084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800609) (lf 7969930263337716285448) (lf 53332555800609) (lf 53332555800609)) (lf 3375425)) (node (node (lf 12819095707) (lf 1035953267949748324) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 8634058113476532584506) (lf 6644392003) (lf 6644392003)) (node (lf 8121000009) (lf 7010483405318030360596) (lf 8121000009) (lf 8121000009)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 16643981398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 972865488697360416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 7305658340891777351716) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 123154631229492) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 1008926169741606952) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352149) (lf 6272631650169745866760) (lf 14564352149) (lf 14564352149)) (node (lf 3195157) (lf 7969930293024530235454) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 112159246434380) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 125351037157428) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (lf 3375437)) (node (node (lf 1008911880453079184) (lf 126454307012636) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543875) (lf 8634085138372831739968) (lf 15369543875) (lf 15369543875)) (node (lf 130307900334283) (lf 6125012669280108625942) (lf 130307900334283) (lf 130307900334283)) (lf 10469212171))) (node (node (node (lf 1122439) (lf 112155286634507) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 1008892084880736284) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 7010393326728413020168) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007723) (lf 828755801064947750) (lf 1007723) (lf 1007723))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 5436088337) (lf 5436088337)) (node (lf 837769598262853778) (lf 8486322023603420708908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 828755799051681800) (lf 66526426882121) (lf 66526426882121)) (lf 3211553)) (node (node (lf 10478164982626875818004) (lf 123151745466379) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575583) (lf 864791189785149494) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 7453232280287582666764) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 15235113123) (lf 109962706092076) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 9150611991234194735176) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 7674737329858134196246) (lf 7315693645) (lf 7315693645)) (lf 12886007872)))) (node (node (node (node (lf 548871) (lf 15436177510) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 12482953274) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 1053967664244621398) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449747505) (lf 747682206847385626) (lf 7449747505) (lf 7449747505))) (node (node (lf 1400971) (lf 837764098019508268) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 864785690750451752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 2105569) (lf 7453277332776530870314) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 1053944576446644282) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8412697176895033917484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 7453340364479616499720) (lf 6510321741) (lf 6510321741)) (lf 3359031)) (node (node (lf 4228128799) (lf 1026943869403299936) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 8634058111277509328950) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720617126) (lf 5682272796012252938260) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359091))) (node (node (node (lf 1335443) (lf 837755296490422283) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 128656283091016) (lf 3288670217) (lf 3288670217)) (node (lf 99739700883462732043010058) (lf 8634112179761805312100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 7305658338692754096160) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 100064886702132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1116998268757737512) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 828747002958528520) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 891820490707484740) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 1116998270033264704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 1053944574500094004) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738600452128) (lf 7010429357724455305228) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506497)) (node (node (lf 53330676293649) (lf 1117018061242564708) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 8043681241621995257920) (lf 15235326147) (lf 15235326147)) (node (lf 991273) (lf 7305658332095684329492) (lf 991273) (lf 991273)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 1053928081825431563) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649251) (lf 136354072559706) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 104465953677374) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 7010528450110397169700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 126450682724363) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1035953265466703912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14094467220) (lf 7305649318299359805448) (lf 14094467220) (lf 14094467220)) (node (lf 3227927) (lf 7969903275824812474438) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539944263818) (lf 1008918473160097803) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 1053962166686400564) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (lf 3539277)) (node (node (lf 6644080675) (lf 12214255656) (lf 6644080675) (lf 6644080675)) (node (lf 13490495621) (lf 918844280918343752) (lf 13490495621) (lf 13490495621)) (node (lf 131407411765419) (lf 7305631311597431685142) (lf 131407411765419) (lf 131407411765419)) (lf 1138728))) (node (node (node (lf 1122313) (lf 119855827861544) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 918820090991247388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 7969624018563054534664) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007709) (lf 7305703377987562766374) (lf 1007709) (lf 1007709))) (node (node (lf 11879456909) (lf 1035927976698888203) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 864785692227010604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885001) (lf 765686709752250376) (lf 16711885001) (lf 16711885001)) (lf 3309863)) (node (node (lf 88521223397525) (lf 126450683002891) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292335) (lf 8633941017687197483062) (lf 12819292335) (lf 12819292335)) (node (lf 1062975421309026468) (lf 7453250294686092181516) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490145)) (node (node (lf 55528357437477) (lf 125355869110316) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1117004865827684428) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 7969930271034297679894) (lf 15906726093) (lf 15906726093)) (lf 13691314252)))) (node (node (node (node (lf 1106053) (lf 16643981319) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 8634085152666482901082) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385143260282928) (lf 7453250302382673575962) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 42334217707533) (lf 94567060389932) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 109955995041832) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 7010438362724686807048) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248821441) (lf 8781541985277836836906) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312403) (lf 1116994971498381370) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 8634085127377715462188) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 882780300064096264) (lf 53332690001999) (lf 53332690001999)) (lf 3440955)) (node (node (lf 6375596059) (lf 1035951068926492768) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 8634085132875273601078) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040425) (lf 675621314274443284) (lf 6913040425) (lf 6913040425)) (lf 3375481))) (node (node (node (lf 872488965) (lf 918820090991050763) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 123158993305676) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416455883) (lf 747672312786239496) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 7305703374689027883040) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 109955995041803) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 1117002666804314152) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 6125039683181291503624) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 972886383511928902) (lf 3326221) (lf 3326221))) (node (node (lf 50031738707987) (lf 1008916276754251848) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844221082) (lf 109956934729780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622460577) (lf 7305586270103599759372) (lf 123709622460577) (lf 123709622460577)) (lf 3227975)) (node (node (lf 123705863954589) (lf 1117021358502264843) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 8265060184905422045248) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7305703368091958116372) (lf 61030076604459) (lf 61030076604459)) (lf 1105931))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 136354475212896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 936856482484977732) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 7305703376888051138596) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 136348502523956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 1117019159478976552) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7010510420318724866056) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 972886377472131142) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 1035940071326973963) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 1053965465221333044) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772475619) (lf 7969714092754625363980) (lf 15772475619) (lf 15772475619)) (lf 3440987)) (node (node (lf 11208532131) (lf 704552) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1053952271081717832) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613)) (lf 1105972))) (node (node (node (lf 9740205152083120300038) (lf 125351036780555) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577771) (lf 7527091322972686172188) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 6493920521460625080328) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105533) (lf 101166210596902) (lf 2105533) (lf 2105533))) (node (node (lf 11879587985) (lf 1116992772475125814) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 900814489246040108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 103914386186389) (lf 136348502523990) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 8265060179407863906358) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927719) (lf 7453277316283856453644) (lf 7449927719) (lf 7449927719)) (lf 3506533)) (node (node (lf 125905692565667) (lf 704564) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 8634085144969901506636) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 7010483408616565243930) (lf 15906480301) (lf 15906480301)) (lf 704523)))) (node (node (node (node (lf 1597573) (lf 85764591550475) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 125357211287616) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 9150612001129799385178) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974947) (lf 855768597904474138) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 1026915279751708683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 125351036878888) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 7674521149379438624776) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 972878686393663536) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 105558888153099) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 891787499318853640) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211583)) (node (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 8634112154473037873206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121016361) (lf 7305604288900155785236) (lf 8121016361) (lf 8121016361)) (lf 3506553))) (node (node (node (lf 1409392645) (lf 981870489734168604) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 14630469718) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416439491) (lf 101165137092630) (lf 120410416439491) (lf 120410416439491)) (node (lf 958565) (lf 6272640672762163413028) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 5771788299) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 1035940071326973992) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 7453205256490795139080) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 972891881070067792) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 1053952271081603083) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 1117002666804314164) (lf 12953559227) (lf 12953559227)) (node (lf 140752589619360) (lf 6272586616372495335436) (lf 140752589619360) (lf 140752589619360)) (lf 3195211)) (node (node (lf 123708011454609) (lf 102265050841116) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495683) (lf 8265123235300205346880) (lf 13490495683) (lf 13490495683)) (node (lf 109412288176133265261412394) (lf 7453376399873705295892) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 9060401163))) (node (node (node (lf 73735) (lf 9328558120) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 6124949611188743929864) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905775325369) (lf 909828290805055524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1053936877918650412) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 7674593206973476683784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473693)) (node (node (lf 18143888187405) (lf 1117004865827602443) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 1117021358502264884) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 6272640659568023879692) (lf 1876069) (lf 1876069)) (lf 3162463)) (node (node (lf 11476983971) (lf 15435874344) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 9150566955237920948296) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742765) (lf 855785094336987158) (lf 7315742765) (lf 7315742765)) (lf 12214951990))) (node (node (node (lf 109960357789828) (lf 128649974317067) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125901) (lf 7527172387765978988572) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 17248936127) (lf 7674737338654227218470) (lf 17248936127) (lf 17248936127))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 855785093397463048) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 103914386137229) (lf 1026940570868416602) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 1008906378532274230) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 7305766414088694906892) (lf 131407143526599) (lf 131407143526599)) (lf 3441003)) (node (node (lf 1026915284114751620) (lf 15435874356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286983) (lf 9150611993433217990732) (lf 5973286983) (lf 5973286983)) (node (lf 16040943847) (lf 6493992588950267789338) (lf 16040943847) (lf 16040943847)) (lf 14630871130))))) (node (node (node (node (node (lf 155653) (lf 15301640203) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 1026943867054456918) (lf 48933166948361) (lf 48933166948361)) (node (lf 1076488969238724782) (lf 7305658335394219212826) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 614411) (lf 94567328546860) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 8412724189696705167388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 5682272789415183171592) (lf 14027448523) (lf 14027448523)) (node (lf 17181819070) (lf 828759099868315690) (lf 17181819070) (lf 17181819070))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1026915279752052780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 972878683709308936) (lf 6510321755) (lf 6510321755)) (lf 3424565)) (node (node (lf 846764701413179532) (lf 1117012562409111563) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171361) (lf 8265123229802647207990) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720846502) (lf 7969885229540465754124) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457393))) (node (node (node (lf 1204363) (lf 819740903148535836) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 123158724870216) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033081294923) (lf 9150612004428334268512) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 8781559990880253329434) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 1116987273641295883) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1035927976698888232) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322191048) (lf 6125012661583527231496) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3227913) (lf 7969885249331675054128) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 1035933476740448320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559963) (lf 1026920777309929524) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555735073) (lf 972852292611670024) (lf 53332555735073) (lf 53332555735073)) (lf 3408193)) (node (node (lf 12819095703) (lf 1053967664244621323) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9150593969139103825978) (lf 13356277955) (lf 13356277955)) (node (lf 8120999977) (lf 7305631310497920057364) (lf 8120999977) (lf 8120999977)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1026906486276390940) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 123159932829786) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 101166076616740) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 125351036878859) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1026943867054456872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564237461) (lf 6493992579054663139336) (lf 14564237461) (lf 14564237461)) (node (lf 3227925) (lf 7674737355146901635140) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 981896878013235276) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 136347495612468) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3440973)) (node (node (lf 1008911880453062800) (lf 136349911810076) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758963909) (lf 9150593972437638709312) (lf 13758963909) (lf 13758963909)) (node (lf 130307900137643) (lf 6272586621870053474326) (lf 130307900137643) (lf 130307900137643)) (lf 10470121500))) (node (node (node (lf 1237127) (lf 112159514787880) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 1026906483658653724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 7231754255613330292744) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007707) (lf 7305676356389798494246) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 8633895976193365557292) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 7010528434717234380808) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 10478164982626875817996) (lf 125353386082390) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819325111) (lf 8043645207327418089526) (lf 12819325111) (lf 12819325111)) (node (lf 129757741859012) (lf 6494019602851450667020) (lf 129757741859012) (lf 129757741859012)) (lf 3342687)) (node (node (lf 1351717) (lf 11543429164) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 9150620998433449492552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693613) (lf 7969885235038023893014) (lf 7315693613) (lf 7315693613)) (lf 12885426187)))) (node (node (node (node (lf 286739) (lf 15704580202) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416009) (lf 1117018059967332438) (lf 5436416009) (lf 5436416009)) (node (lf 893009) (lf 6494019610548032061466) (lf 893009) (lf 893009))) (node (node (lf 1663115) (lf 864785690750451723) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 900814488306286632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 6272568599774962565128) (lf 16040714443) (lf 16040714443)) (node (lf 2105537) (lf 7674638261661448142890) (lf 2105537) (lf 2105537))) (node (node (lf 14161240211) (lf 1053944574500093963) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 8634058105779951190060) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 855758702299824136) (lf 6510321693) (lf 6510321693)) (lf 3522871)) (node (node (lf 6375612447) (lf 1026943867054456843) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 9150566945342316298294) (lf 141300197695649) (lf 141300197695649)) (node (lf 843877) (lf 828744804740546580) (lf 843877) (lf 843877)) (lf 3391859))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 1597587) (lf 1597587)) (node (lf 10920688686960707141640) (lf 136352864600136) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99740291179273090748661770) (lf 9150621013826612281444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 7305676353091263610912) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 102263641554996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 981894675969933352) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 7010456377123196321800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 936856486981271620) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 918844284475113544) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1008911876090232884) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738332016672) (lf 7305577262904345001996) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522881)) (node (node (lf 10625612834976808796176) (lf 1053968763756265483) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 8265042170506912530496) (lf 13624729795) (lf 13624729795)) (node (lf 598057) (lf 7453232284685629177876) (lf 598057) (lf 598057)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 1053928084040663068) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 125359358771296) (lf 129205167022243) (lf 129205167022243)) (node (lf 51132727140427) (lf 108864000188486) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712130743) (lf 7453250307880231714852) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 126453166161972) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 1053967664244621352) (lf 105564995960976) (lf 105564995960976)) (node (lf 14497120404) (lf 6272640657369000624136) (lf 14497120404) (lf 14497120404)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079))) (node (node (lf 8043618171440365453450) (lf 1008918476045942860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244527) (lf 1117012562409111604) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772459235) (lf 7010483400919983849484) (lf 15772459235) (lf 15772459235)) (lf 3359063)) (node (node (lf 2886000675) (lf 12885426216) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 8043699260418551283784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071986469458690218) (lf 6272631657866327261206) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 11543830572))) (node (node (node (lf 9740061023700435124228) (lf 119856096297000) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532859376786243596) (lf 1008892084880834588) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323533) (lf 5534689829625983565832) (lf 130306155323533) (lf 130306155323533)) (node (lf 893021) (lf 891813892429758502) (lf 893021) (lf 893021))) (node (node (lf 14026940557) (lf 1053942377423388726) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 8265006130714777223212) (lf 1499191) (lf 1499191)) (node (lf 136354476007624) (lf 828759097586614280) (lf 136354476007624) (lf 136354476007624)) (lf 3457321)) (node (node (lf 88521223397517) (lf 128651921014870) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 129757741613220) (lf 7674611223571009454092) (lf 129757741613220) (lf 129757741613220)) (lf 3514795)) (node (node (lf 55528894308389) (lf 136350985551916) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 8412697194487219961932) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 6125039693076896153626) (lf 15906726061) (lf 15906726061)) (lf 13690830859)))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 109964048269376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 9150593986731289870426) (lf 119310502109321) (lf 119310502109321)) (node (lf 958563) (lf 7674611231267590848538) (lf 958563) (lf 958563))) (node (node (lf 42333143932933) (lf 981879286095626284) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259887) (lf 112155286732840) (lf 4228259887) (lf 4228259887)) (node (lf 5436448841) (lf 7231799291609604079624) (lf 5436448841) (lf 5436448841)) (node (lf 3195139) (lf 7674755355251759988778) (lf 3195139) (lf 3195139))) (node (node (lf 10537312389) (lf 900825487919087680) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 9150593961442522431532) (lf 16644513974) (lf 16644513974)) (node (lf 53332690001951) (lf 7453376393276635529224) (lf 53332690001951) (lf 53332690001951)) (lf 3473723)) (node (node (lf 4228112407) (lf 1053965467167572064) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545760) (lf 9150593966940080570422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 991335) (lf 6125012668180596998164) (lf 991335) (lf 991335)) (lf 3408249))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 1409359877) (lf 1409359877)) (node (lf 58826892337187) (lf 125358016593996) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410282221763) (lf 891787500862357512) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 891813892027105312) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 112159246352436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 981896874993221672) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 828750301493461000) (lf 5839151123) (lf 5839151123)) (node (lf 3162383) (lf 108863999950918) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 1008916274136809483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 981894675969933364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345441441) (lf 7453160222693544607756) (lf 141302345441441) (lf 141302345441441)) (lf 3260743)) (node (node (lf 123708011454623) (lf 1117021359777448042) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 9150503900445091135552) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 891813891221798932) (lf 58830516477995) (lf 58830516477995)) (lf 85770966892555))) (node (node (node (lf 13221666949) (lf 94567328481320) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 128658162139236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140365) (lf 5534653800828964536328) (lf 51132727140365) (lf 51132727140365)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 136347495333899) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 900814488306352172) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 7231871349203642138632) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 1071965570348073030) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 1035940073810214988) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148511) (lf 1117015860944044084) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 6493992581253686394892) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 11476967587) (lf 14630469672) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 1117002666804428872) (lf 15369543813) (lf 15369543813)) (node (lf 893035) (lf 828755799991205910) (lf 893035) (lf 893035)) (lf 1138740))) (node (node (node (lf 79174032212100) (lf 125353654517800) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 8264961085922410414108) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 828743704423596040) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941693) (lf 1071957877524906022) (lf 1941693) (lf 1941693))) (node (node (lf 14027071633) (lf 864793387331960843) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 8412616112101741101100) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961290) (lf 7453277314084833198088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309867)) (node (node (lf 103914386186381) (lf 136347495612427) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 8486421108292781178934) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 891813890684928012) (lf 6912794663) (lf 6912794663)) (lf 3539301)) (node (node (lf 125905692565637) (lf 14630469684) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 9150593979034708475980) (lf 48933703852103) (lf 48933703852103)) (node (lf 1067481769849749676) (lf 7305631313796454940698) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1138774)))) (node (node (node (node (lf 1138823) (lf 774704900767711243) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 136352327729216) (lf 2751782949) (lf 2751782949)) (node (lf 936859236700815496) (lf 8634112174264247173210) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 7305793443383040573466) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 1026915282369413164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 126450682724392) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 7969669054559328321544) (lf 123709085573321) (lf 123709085573321)) (node (lf 3482023) (lf 7305766433879904206896) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856606773254) (lf 1008911876090232843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 8634112148975479734316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913148743045081579550) (lf 8781541966586139164680) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277119)) (node (node (lf 10805829783) (lf 1117015860944044043) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 9150639002936354357302) (lf 4765294659) (lf 4765294659)) (node (lf 991333) (lf 7969687075554907602964) (lf 991333) (lf 991333)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 15033172054) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 765696606900404250) (lf 129207314800843) (lf 129207314800843)) (node (lf 958517) (lf 6494001601647080685604) (lf 958517) (lf 958517))) (node (node (lf 1433745) (lf 119855827861556) (lf 1433745) (lf 1433745)) (node (lf 4362477609) (lf 1053954470104891432) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 7969714090555602108424) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 118759604600920) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 1117002667811340360) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 981896874993221684) (lf 12685107373) (lf 12685107373)) (node (lf 140752589553824) (lf 828747003226963980) (lf 140752589553824) (lf 140752589553824)) (lf 3260747)) (node (node (lf 864779649745649808) (lf 109961632350236) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907571876035) (lf 8412697187890150195264) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288167125515646877738) (lf 7674737328758622568468) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 126452897726475))) (node (node (node (lf 188423) (lf 102263909990440) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 918820090991149084) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 6272523563778688778248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140754200477912) (lf 936849888569327652) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5435957261) (lf 918834388870463542) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 819749695953223724) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 747672311242735624) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 51129505521685) (lf 1117004867103031372) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575611) (lf 8412553067204515938358) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076771388835266596) (lf 6494001588452941152268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211615)) (node (node (lf 12013854883) (lf 15704342568) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 8634085142770878251080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893029) (lf 891813891356016662) (lf 893029) (lf 893029)) (lf 12483354682))) (node (node (node (lf 1138699) (lf 128652189450280) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 8043681221830785957916) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 7453151213295266594824) (lf 5302214727) (lf 5302214727)) (node (lf 16577847487) (lf 7969885243834116915238) (lf 16577847487) (lf 16577847487))) (node (node (lf 1812111379) (lf 1008908580441292858) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8412634126500250615852) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698561738) (lf 882806691161735176) (lf 14698561738) (lf 14698561738)) (lf 3506477)) (node (node (lf 720662262378037388) (lf 1026940571136852058) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 1026920777310191670) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 855760901323079692) (lf 131407143526567) (lf 131407143526567)) (lf 3457387)) (node (node (lf 125355399856260) (lf 15704342580) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 8634112166567665778764) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 828752501724708890) (lf 16040943823) (lf 16040943823)) (lf 15033491552))))) (node (node (node (node (node (lf 286725) (lf 15301959780) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 109963645616186) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899512329) (lf 1053965465221333078) (lf 4899512329) (lf 4899512329)) (node (lf 909393) (lf 7453232287984164061210) (lf 909393) (lf 909393))) (node (node (lf 1155211) (lf 837764097751072812) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 8486529180390187106332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 5903633718300100444168) (lf 14027448519) (lf 14027448519)) (node (lf 16510730430) (lf 7010555475006696325162) (lf 16510730430) (lf 16510730430))) (node (node (lf 14161191059) (lf 1035930175722176523) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1116987273641639980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 101164197330952) (lf 6241869901) (lf 6241869901)) (lf 3473717)) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 8412697182392592056374) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071983720075411622) (lf 891789698342109196) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023))) (node (node (node (lf 1335435) (lf 819740897712504843) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 125357748158536) (lf 3288670245) (lf 3288670245)) (node (lf 50032947060803) (lf 9150621011627589025888) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 7305649331493499338784) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 1008908577555300392) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 6272586614173472079880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 1053947873035026443) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916399583387) (lf 1053942375476805684) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 1071931485487611912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 1318945) (lf 1053967666459263076) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8634103149472806371386) (lf 13624713411) (lf 13624713411)) (node (lf 6778593321) (lf 7969714097152671875092) (lf 6778593321) (lf 6778593321)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1035913683047514123) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 125358956118106) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 101166479269930) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986667575) (lf 6494019616045590200356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 125353654517812) (lf 1302663) (lf 1302663)) (node (lf 105564995961004) (lf 1035951066443415592) (lf 105564995961004) (lf 105564995961004)) (node (lf 14497235140) (lf 828752500516749320) (lf 14497235140) (lf 14497235140)) (node (lf 3277077) (lf 7969885260326791331908) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 981896874993221643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 1008926169741606964) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181459523) (lf 7674539165976971395084) (lf 7181459523) (lf 7181459523)) (lf 3457357)) (node (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 8634103152771341254720) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407411962059) (lf 828747003898052630) (lf 131407411962059) (lf 131407411962059)) (lf 1105960))) (node (node (node (lf 1368199) (lf 9060401192) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 1035913683047612444) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886871693) (lf 7305541231908302716936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007675) (lf 8781415882289246978086) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 1008906381418037302) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 9150404810258172526636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272265) (lf 7305676339897124077576) (lf 15101272265) (lf 15101272265)) (lf 3277089)) (node (node (lf 10478164980977407000588) (lf 125353654517846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325103) (lf 8265006136212335362102) (lf 12819325103) (lf 12819325103)) (node (lf 129757741858980) (lf 828755799320117260) (lf 129757741858980) (lf 129757741858980)) (lf 3408225)) (node (node (lf 29140078338083) (lf 119858310889516) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035937878814244998) (lf 9150639012831959007304) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 891795195900248086) (lf 7315497005) (lf 7315497005)) (lf 13422878792)))) (node (node (node (node (lf 548899) (lf 15704342539) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 125356808634426) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286921) (lf 1117021358502264918) (lf 5973286921) (lf 5973286921)) (node (lf 892977) (lf 828755800259641370) (lf 892977) (lf 892977))) (node (node (lf 1155085) (lf 900814492802809900) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 918828887084204072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 6493929528659879837704) (lf 16040714439) (lf 16040714439)) (node (lf 17249018081) (lf 909828291207708714) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 1053944576715079738) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 9150566939844758159404) (lf 12886417590) (lf 12886417590)) (node (lf 6241755165) (lf 7305793433487435923464) (lf 6241755165) (lf 6241755165)) (lf 3359035)) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 8412724203990356328502) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121016421) (lf 7010438369321756573716) (lf 8121016421) (lf 8121016421)) (lf 3424627))) (node (node (node (lf 1597603) (lf 900805692213133323) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 13690912844) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 9150639028225121796196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 7453250305681208459296) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980976582794) (lf 102263909990452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1026930672914726952) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229187940496) (lf 7305604282303086018568) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244301) (lf 107764488323140) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 109960223178824) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 1116998268757737524) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944727638820388896) (lf 7969660049559096819724) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3547567)) (node (node (lf 10625756950164884652048) (lf 1117019159478976523) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 8120770601) (lf 828755799856988180) (lf 8120770601) (lf 8120770601)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 126458870415456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 118759604838488) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023655) (lf 828759099465662500) (lf 2023655) (lf 2023655))) (node (node (lf 1695903) (lf 128649974415371) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 1117018059967332392) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 6494001586253917896712) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 1026932871938015243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 1026943867054456884) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 3422871587) (lf 13422362664) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 9150503904843137646664) (lf 15369609413) (lf 15369609413)) (node (lf 1062978719843958954) (lf 6493992586751244533782) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 11543085067))) (node (node (node (lf 9740205138888510980100) (lf 123154362794024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 1026906483658752028) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 5682263782215928414216) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1711434936395595868) (lf 909828290939273254) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805715081) (lf 1053942377691824182) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 9150449846254446313516) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7010555456314998652936) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 103914654638235) (lf 128649974693899) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084410014100092207262) (lf 918834385313693750) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 8781415867995595816972) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 29140078338053) (lf 13422362676) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964805) (lf 9150566957436944203852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 6272613645666841002010) (lf 15906676941) (lf 15906676941)) (lf 13691347020)))) (node (node (node (node (lf 1204357) (lf 16643981323) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 12885606464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 8486529214475047567450) (lf 119311039013001) (lf 119311039013001)) (node (lf 958547) (lf 765696605356900378) (lf 958547) (lf 958547))) (node (node (lf 42334217674757) (lf 1008900880973791243) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449485359) (lf 5771788328) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 7305586267904576503816) (lf 6510223437) (lf 6510223437)) (node (lf 3260675) (lf 7969903260431649685546) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 918839882200645643) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 8486529189186280128556) (lf 16644571321) (lf 16644571321)) (node (lf 52232909938767) (lf 7674737322161552801800) (lf 52232909938767) (lf 52232909938767)) (lf 3506491)) (node (node (lf 6375596055) (lf 1053965465221333003) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 8486529194683838267446) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 843849) (lf 828747003763834900) (lf 843849) (lf 843849)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 85770967367708) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 126457528238156) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 738667312957390860) (lf 129206375243971) (lf 129206375243971)) (node (lf 135255098540210) (lf 7305766425083811184672) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187979) (lf 112159514787892) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 1008918473160097832) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 7231844327605877866504) (lf 1794259) (lf 1794259)) (node (lf 3211535) (lf 1071965575314260038) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 1026930672914726923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 1008916274136809524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345375905) (lf 6051225687487578062860) (lf 141302345375905) (lf 141302345375905)) (lf 3342663)) (node (node (lf 123705863938193) (lf 10469310492) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 1008911876090413120) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 7305766418486741418004) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9060122635))) (node (node (node (lf 13221798021) (lf 9060122664) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 5682227753418909384712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147481) (lf 882806693040783396) (lf 8121147481) (lf 8121147481))) (node (node (lf 1140957193) (lf 136348770959412) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 94563771777068) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391773) (lf 7969930299621600002122) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 1053954470104891403) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1053967664244621364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 828752500785184780) (lf 15772442819) (lf 15772442819)) (lf 3490139)) (node (node (lf 12013838499) (lf 15033172008) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8486484168583169130568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 7453250300183650320406) (lf 7315742821) (lf 7315742821)) (lf 12214919222))) (node (node (node (lf 900799099506311300) (lf 126450682626059) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 8412535038512355262492) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027648652) (lf 7010429355525432049672) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17181802684) (lf 7305793449980110340134) (lf 17181802684) (lf 17181802684))) (node (node (lf 14027202705) (lf 918836583665713163) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 8486403088396713525292) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 7674638242969750470664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375405)) (node (node (lf 88521223348365) (lf 1008926169741606923) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 9150503894947532996662) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 909828289194442764) (lf 56631493189671) (lf 56631493189671)) (lf 3359083)) (node (node (lf 94569074278532) (lf 15033172020) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 8486529206778466173004) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 7969714100451206758426) (lf 1957999) (lf 1957999)) (lf 14630838362)))) (node (node (node (node (lf 1204359) (lf 85770967089180) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 112163608428616) (lf 26940786663433) (lf 26940786663433)) (node (lf 972888033719779464) (lf 9150639022727563657306) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007715) (lf 7453376403172240179226) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 128649974415400) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 675614717204676616) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 1026926274868150283) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909018) (lf 9150638997438796218412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 7674755336560062316552) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 12819112095) (lf 1117015862219309152) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 7527172404258653405242) (lf 5033730115) (lf 5033730115)) (node (lf 827465) (lf 693635712783958036) (lf 827465) (lf 827465)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 15301640278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 909811795379175450) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023543) (lf 828753601907441700) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 119852807651339) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 1117004865827602472) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 720650713478463496) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 7674737351848366751806) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 1117002666804314123) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 1008918473160097844) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214162190496) (lf 7010456379322219577356) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293515)) (node (node (lf 1008894837821505680) (lf 119857237147676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931139) (lf 8634058116775067467840) (lf 13758931139) (lf 13758931139)) (node (lf 131407546245323) (lf 7969885233938512265236) (lf 131407546245323) (lf 131407546245323)) (lf 136348770959367))) (node (node (node (lf 319495) (lf 105562444922920) (lf 319495) (lf 319495)) (node (lf 59926403964941) (lf 85767678656540) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 6493884492663606050824) (lf 114912724082885) (lf 114912724082885)) (node (lf 140754200477880) (lf 7674737337554715590692) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214731785) (lf 100064618528822) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 8264961094718503436332) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 8781397851398063046664) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 51129505521677) (lf 119855827861590) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575607) (lf 7379562420672666271798) (lf 12953575607) (lf 12953575607)) (node (lf 130307497681093) (lf 828753600296828940) (lf 130307497681093) (lf 130307497681093)) (lf 3244383)) (node (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893005) (lf 972878684648833046) (lf 893005) (lf 893005)) (lf 12482723851))) (node (node (node (lf 106507) (lf 136347495235595) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 8412634117704157593628) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 7674512142180183867400) (lf 6375989323) (lf 6375989323)) (node (lf 17181884654) (lf 8781541983078813581350) (lf 17181884654) (lf 17181884654))) (node (node (lf 1812127763) (lf 1026922978682372154) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 8486421102795223040044) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698561690) (lf 891813890416492552) (lf 14698561690) (lf 14698561690)) (lf 3522861)) (node (node (lf 846764701413228692) (lf 1035947770123173978) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691389089) (lf 1035927976699150390) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 7305793435686459179020) (lf 127008828350631) (lf 127008828350631)) (lf 3506539)) (node (node (lf 1026915284114751620) (lf 16643981364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 9150621000632472748108) (lf 4899528713) (lf 4899528713)) (node (lf 16040943791) (lf 7305649328194964455450) (lf 16040943791) (lf 16040943791)) (lf 15033171979))))) (node (node (node (node (node (lf 548869) (lf 15436144742) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 112162668904506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 1117015860944044118) (lf 5973352521) (lf 5973352521)) (node (lf 909361) (lf 7969741122048971030554) (lf 909361) (lf 909361))) (node (node (lf 1269899) (lf 837764092583575563) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 8634103132980131954716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 6051207670890045292552) (lf 16040730831) (lf 16040730831)) (node (lf 2105593) (lf 7305703380186586021930) (lf 2105593) (lf 2105593))) (node (node (lf 10403111059) (lf 1035930178205564986) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8265123224305089069100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 7305766411889671651336) (lf 6241869853) (lf 6241869853)) (lf 3522869)) (node (node (lf 2214846487) (lf 1026943867054456839) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 8486484158687564480566) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108012517094375590) (lf 909804096851623948) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506545))) (node (node (node (lf 1597579) (lf 819740903416971292) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 126457259802696) (lf 2751766537) (lf 2751766537)) (node (lf 58829979623499) (lf 9150639026026098540640) (lf 58829979623499) (lf 58829979623499)) (node (lf 111830139851395718072385586) (lf 828753601639006240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6346382602072256233604) (lf 100064618266676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1035933474257109032) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 6493947543058389352456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 972881985465417790) (lf 3293449) (lf 3293449))) (node (node (lf 100065692762246) (lf 1116998268757737483) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276715) (lf 102260353220660) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517664) (lf 828743704692031500) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473729)) (node (node (lf 53330676293661) (lf 1117018059967332363) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 900825484362317888) (lf 14161584323) (lf 14161584323)) (node (lf 991305) (lf 6272640663966070390804) (lf 991305) (lf 991305)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 1035913685531148316) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 128657491050586) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 909820591472197674) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040055) (lf 828755800930730020) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 126452897726516) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 1053965465221333032) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497235092) (lf 7010501413119470108680) (lf 14497235092) (lf 14497235092)) (node (lf 3162391) (lf 891820484667686980) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 981896878281670732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 1026940568519524404) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 7969687071156861091852) (lf 7181459491) (lf 7181459491)) (lf 3490125)) (node (node (lf 2885984291) (lf 426024) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 9150611986836148224064) (lf 15369576645) (lf 15369576645)) (node (lf 131407411962027) (lf 7305604289999667413014) (lf 131407411962027) (lf 131407411962027)) (lf 327691))) (node (node (node (lf 1630343) (lf 5771689995) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 1116978477548240924) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323589) (lf 7453115184498247565320) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007725) (lf 828759099599880230) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 1026920779927552054) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 7379535393577343860780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950553) (lf 7453250292487068925960) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 10478164982626875768844) (lf 126452897726550) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325087) (lf 8412580088802280210486) (lf 12819325087) (lf 12819325087)) (node (lf 125909249589412) (lf 7305676342096147333132) (lf 125909249589412) (lf 125909249589412)) (lf 3473761)) (node (node (lf 29140078370853) (lf 123156845821996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 1026932871938097228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726117) (lf 909809594409762838) (lf 15906726117) (lf 15906726117)) (lf 13422911560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15704612970) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 128655343566906) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 8412724223781565628506) (lf 119311039013061) (lf 119311039013061)) (node (lf 663601) (lf 7305676349792728727578) (lf 663601) (lf 663601))) (node (node (lf 24740957921293) (lf 918828887084204043) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 828744803935240200) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 7674737340853250474026) (lf 17249018049) (lf 17249018049))) (node (node (lf 1243008891726479364) (lf 1116994970222805003) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136352328261814) (lf 8412724198492798189612) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 7674728314962298044424) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 4228112411) (lf 1035951066443415563) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 8486511180285328752694) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913040457) (lf 7305586274501646270484) (lf 6913040457) (lf 6913040457)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 900805696709787676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 119860458373196) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 9150639029324633423974) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 828759099197227040) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 105557411659787) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1035937872303685672) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 936857586492899398) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 981894679258415176) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221098) (lf 918844280247222324) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345441489) (lf 5682272791614206427148) (lf 141302345441489) (lf 141302345441489)) (lf 3162439)) (node (node (lf 10625756967207516225552) (lf 1117019160754192486) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 8043699256020504772672) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 7453250299084138692628) (lf 1925227) (lf 1925227)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 128657893703776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 12349038686) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023607) (lf 7010555471708161441828) (lf 2023607) (lf 2023607))) (node (node (lf 1695919) (lf 128652189450292) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1053968763756265512) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 828753600028393480) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 936857580453101638) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 1026932874555457612) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 1035951066443415604) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 7453205258689818394636) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 6644097059) (lf 13690830888) (lf 6644097059) (lf 6644097059)) (node (lf 13758931077) (lf 1008916274136924232) (lf 13758931077) (lf 13758931077)) (node (lf 1071985919098699946) (lf 828753600967917590) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 11543863340))) (node (node (node (lf 79791760605864921497911300) (lf 123154631229480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1035913683047710748) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 6124985639985762959368) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105581) (lf 972878685722574886) (lf 2105581) (lf 2105581))) (node (node (lf 14026940553) (lf 1116992771199516683) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398212635) (lf 7231916385199915925512) (lf 51133398212635) (lf 51133398212635)) (lf 3195179)) (node (node (lf 86322065875085) (lf 128652189450326) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8043699250522946633782) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 7305703363693911605260) (lf 7449927751) (lf 7449927751)) (lf 3457381)) (node (node (lf 55528894341157) (lf 13690830900) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 8412724216084984234060) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 828750302701420570) (lf 15906676909) (lf 15906676909)) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 16644137080) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 119859653066816) (lf 26940786663461) (lf 26940786663461)) (node (lf 972891882211819716) (lf 8634103167064992415834) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007735) (lf 7453277323980437848090) (lf 1007735) (lf 1007735))) (node (node (lf 42334217805837) (lf 1008900883859898412) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 123151745187880) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 7453160220494521352200) (lf 6510223433) (lf 6510223433)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163))) (node (node (lf 47832446984211) (lf 105562176667712) (lf 47832446984211) (lf 47832446984211)) (node (lf 1531963) (lf 8634103141776224976940) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 7969885227341442498568) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875)) (node (node (lf 6375858207) (lf 1053965467436007520) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 8634103147273783115830) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 843817) (lf 7010456383720266088468) (lf 843817) (lf 843817)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 85767678558219) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 136353133035596) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 765688910319009804) (lf 129207314784459) (lf 129207314784459)) (node (lf 991349) (lf 7969930276531855818784) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 9060401204) (lf 1187975) (lf 1187975)) (node (lf 3288703017) (lf 1026932871938015272) (lf 3288703017) (lf 3288703017)) (node (lf 1728707) (lf 7305631303900850290696) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 972888582535184458) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 1035937872303685643) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 1053952271081603124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589619408) (lf 6125012663782550487052) (lf 140752589619408) (lf 140752589619408)) (lf 3162443)) (node (node (lf 123708011454621) (lf 10469408796) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 1116998268757917760) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261609002) (lf 855765299369590804) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 102263641554955))) (node (node (node (lf 1105927) (lf 3489988619) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 6051162634893771505672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1693419988264583256) (lf 891813892295540772) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 837769595309211702) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 1026915279751774252) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 7453232278088559411208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440925)) (node (node (lf 51129237069837) (lf 1053954472319729740) (lf 51129237069837) (lf 51129237069837)) (node (lf 11732412989545260630046) (lf 1117018059967332404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 7453223273088327909388) (lf 15772442787) (lf 15772442787)) (lf 3539291)) (node (node (lf 15235063971) (lf 15301640232) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 8634058121173113978952) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742797) (lf 7305703369191469744150) (lf 7315742797) (lf 7315742797)) (lf 12214255627))) (node (node (node (lf 900799099506311300) (lf 126453166161960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059277) (lf 8486322014807327686684) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 7231790284410349322248) (lf 5436465227) (lf 5436465227)) (node (lf 17249001663) (lf 7453376409769309945894) (lf 17249001663) (lf 17249001663))) (node (node (lf 1204243) (lf 102263641784378) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 9150485875051465343020) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 7969786148149640167432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440941)) (node (node (lf 103914654638229) (lf 1008926172627337306) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187619047604256) (lf 981884780365398070) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 125355869642914) (lf 15301640244) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 8634103159368411021388) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 6272631660065350516762) (lf 7449960551) (lf 7449960551)) (lf 14630469643)))) (node (node (node (node (lf 1335431) (lf 85765396856843) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 13422477384) (lf 3288670247) (lf 3288670247)) (node (lf 972891882211803272) (lf 8486529217773582450784) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1007667) (lf 7674737332057157451802) (lf 1007667) (lf 1007667))) (node (node (lf 81000834017453136398098442) (lf 1053936877918584843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1008906378532012072) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 5903651732698609958920) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 7969876242132420296752) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 1026926277485690944) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957843482) (lf 100061329932340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 909801897828368392) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 10671579287) (lf 1035953265466703883) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8265042167208377647162) (lf 5033746499) (lf 5033746499)) (node (lf 827433) (lf 828750302298767380) (lf 827433) (lf 827433)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 1008892084880637963) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 15704342614) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 936836691678330912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 7010510435711887654948) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 123154362794036) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 125351037157416) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352197) (lf 6125057697579801018376) (lf 14564352197) (lf 14564352197)) (node (lf 3178773) (lf 7969885257028256448574) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 1117002668079775816) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 1117004865827602484) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 1008911880453079196) (lf 123155772080156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311491) (lf 8412724209487914467392) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407546245291) (lf 891794096388620308) (lf 131407546245291) (lf 131407546245291)) (lf 10470088732))) (node (node (node (lf 581639) (lf 109960491499560) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 981870486713860124) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 828739306377019400) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315055288) (lf 6494019617145101828134) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288473609) (lf 100064886964278) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 8412535047308448284716) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 6494019600652427411464) (lf 66526963769431) (lf 66526963769431)) (lf 3178785)) (node (node (lf 85837127537679366701088780) (lf 123154362794070) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953575599) (lf 7527136373262611120182) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 7305658327697637818380) (lf 130307497681061) (lf 130307497681061)) (lf 3277151)) (node (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8486529204579442917448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 892973) (lf 101165136855062) (lf 892973) (lf 892973)) (lf 12483387450))) (node (node (node (lf 221195) (lf 136348770959400) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1026906483659030556) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 7969660047360073564168) (lf 7449731147) (lf 7449731147)) (node (lf 140753999085758) (lf 8781559997477323096102) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10134659219) (lf 1026922976333217803) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8633995055385167888428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698496154) (lf 909828288926007304) (lf 14698496154) (lf 14698496154)) (lf 3375413)) (node (node (lf 846764701413228684) (lf 1035947767908483083) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691323553) (lf 1053942375477067830) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 7453376395475658784780) (lf 135805726941383) (lf 135805726941383)) (lf 3539307)) (node (node (lf 125355869642884) (lf 102266795671606) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436416069) (lf 9150639015030982262860) (lf 5436416069) (lf 5436416069)) (node (lf 16040911055) (lf 6272640667264605274138) (lf 16040911055) (lf 16040911055)) (lf 15033524320))))))
set_option maxRecDepth 524288 in
private def p23360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5e39687168e0f1cb438346fd8e5a1bf236ec72d0db91da63b587688eab1dac3aa47478ed61d1a36dc76b0db51dd63c2877a8e8b1e143a2476f8f0a1dba313c7af0c4d1d8e3d787748e3f1c7c3b1475f8f021d7a372c7810dc91a4e3cf86928cdb1eb433647a78f5619b23d1c7a30cd91e263d4866c8d2b1e9c33646278f12189a007c695001d1a4e349800e9ee318ec7b84f838cc63e0a7a0c6491e813c960448f249e4302247904f2381123c8a78cc0511e3110fe045843e815f021405740ab810a02aa106c065041911060458440888b022c222421580ca0852108c0650421083e032820e8427019410942538112094a126c0890499093e044824e84a302241284eeb81123baa094c063025102a604280a8814f021405340ad810a02b2092c063024901de03080769dbf021c76f4147810e051a0a2c0870289052e043814a87cb019c1f24f0987563c225e1c06517853e9e34486748d831a843cf86c1021d3e962f686749f4711a42534fa18e0a1be63c286f89ecb037c7b2438b871619d42f681f89f3f039c04280a9014e06ec7cf85f1067e0a127cfc0e7010a02a405381bd037617c413f8f009f3b1a4419f8ee28ec317c423640438086039403943e780ce0f9a38ec33b06650e5e3b0871c871f0e5c338838e8e7f1c7c39f46cf8f3a1b3a776c0f902351ae60448eec81671ae405947358e6a0272362c7810d891cbe397869e9f37112425347398f3e1ce2221c08b08853d560598f550239111e04584469f330bb40054f978c8a3bba7a6cf4d088d3e56018809c9f2702f41654f5b8d461bc27a6c02101a13d2e29884aa8d7b1af405946b38d6602ca104cf4b04111e2e3d2878b0c4d1ba60288114806b016410c803500d51a9e06e821d0522002e02c86a70ec21ba4103800b000a3d32353c0590d4e1b347ad471b8f021c6a7c8c25505853d3e00780b31e9e1a4a379c7610de5049e03181269f1f0dec16547358e6a02ca139c04d04e63e360e981f48d6b1ad40594f7b9ef60de27c5c0e905853e267b581aa9edb01447b64f8780b2035404c806d1f0b1a8c356423b863208ea7c1c5030962143c27a4bf5982a109c5fa4f81810208ea7bfc2b506f13df61e385628e1f1e943874f6380b203740c381ab02361b2437143e380ce12141d183e28d5f1bcc3b086ae84f70214074827b1ec53dee3ca87249ef319b43c987a50f453dde1e685688dd71c143c286ea8e9f1e943a747958f2e1e5235dc6bb01653dd631d82d305c93dce0db83949ee30b4c171478381ce1e0a7b7c48701a13db60e881f49ed318ec7b4412380c6068c17c81229ed30b4c7b446ed8f3a1bb27b5c6e30d471e3c3514f6580ba08747b24f6985c63cc418e470d8f5e1c327b3c0f30a6207027b2c03300d51aae3cf86aa9ddf189c3368eef0f113d8e02680a68dcf1b9c377c79f0ddd0e660db83989ebf01747af4f618166026c39ac6b30f3a1aa234cc73501661a6435e46b781660f7435b87318f1e1cc27afc1cb04113d760ba81ba87bf0e7c26a83de9eb701ac001811a9eb3120c0684f579eaa02ca7a9cf5301651b263c786c89eab1b243c786b69ea71ae4365811a8f0702140ba87828d8f1e743634f5180ca0bdc10646d18f021b42397c79d0e5d3d3e3cf86b48e771b443c0873a8293021c0a44f4d823601ac363879d0d3d07fe04481fe8d2f1a5c37447778f4a1dda7a5c6e901661a5c35d41ff855209420fbc1f7002e07fa3c1c04b014d01e603080788d371a6c3c14f4980ce0e8c1f24f4780323d1601681f48823012420847a18f4219b27a1c3c709891c2e247846c829b021c0a6469d8d3a1c2a798cf310e1907760ed81dd0c693d06274865a9e7f1e4c380c7a50e013cf625a8f3b8786131279cc4b5098d3cde0ea802e8e131ebc3844f35834e0dd2799c4df16053cc63d786fe9e170b94381c66d1e161c0a32bc6370cad1e363c686268e9b1d343d786d29e5f191c33f4f2d8f5e1d32795c1b70a791d2e3d7874a9e530cc419982dd049d3c9e3cb8702814302840da817e9e4b0784155824e9e470aa41264f21854e093a346c5ed079a11b2256c4e70d1a196a251c4a3017a12b278fc6870cb93c7619883350112074c154824e9e370d6c1984f1982060452781c3ab1e052ff604584890756111a5fccbf90b16166c5fe4bf997f2164c5fa4407880e34841fa8d16880f101c1fc8d149e2f0cec19a4f158d163c4e19f86749e23019c1f1407580c203b403a4f0f8e661b2e3c086ca9e1b030c064802e9e171e5c3d341d583aa075c31a4f0980ce12241f1475980ce196c32483e680e7018403941c38f3a1d620dfc1c3017206fa783c6470cbd3c16078838705953c0e0458489087d14d629a86749e031a4433a4eff81160e9477f441180c203bc20880749dff1174241843e9dfb19b41b987a30f4a1c8a77dc5f11df30d0c33a4ef7868219d277ac5050cc6109c2eb8ef389e63bc6336874d1ddf1ebc3d04eed85560942775c1d904993ba633185d7084e16e2773c2651dcb19b437c87850f513b8e2f886749dc3198c282842709ed126e24d84a101a13b7e08581469dbb18dc32186569db712dc25c802e9db3199416a834906352f0e0ec82a704292ede28186630a1e12c42794bb58bba142422a4ba7974e137c2708baa974f2e9c2718bb4975b2edc5e184dd17593b5e15c85df04c9) (ReplayFast.packedGroup 6 0x1dd437c8fef1356174c7f8899f126e17bc43a889c9fdf3fbc4a883770ea617743ab87170df224dc43a85eb11393fbe1bb87570e2e1d4c37c85e9126f3fbc2ef889d126e19d27f7c07f00fa020433a8937113a099c15c8fef124124de03f808106763fb243ac3770ea61be403e808104ce0adc43a46d9810602042e985b8836306d40d880d08c27241409f884486ef184c4c787bb00f601fc04086d906ee3ffc4bf900312a2143442284b509fa04fc48290090db201ec3dd8613131e0ddc7ff897f2006254425a84fb0a1a211433587130df2404449b86750b7a19f2808c07d01020d041a18921113a402e15c8266a00710dc27f900b09f53ffe335807f00fa02042838505108a25442f48ffe9ff31be438943779356400c4a8866b0c26263c1bb862b126d0dde4d58613131e01fc04180810d0219f41a385f5056216e4301877f090e1cac38b853b1ff20c7c0d28921120a0ddc15c889d201f17c4806c33b0ce9400e335807f01021414286897f108a12d427d84fd027e24148019009863e0c841a382d50d02193c47450038c26263c04180810e221c4c3ca87750b7216ec7f885f50c32267c33e90090c8e136c32b89ac8db31b64801897ea01718ac34081a10cfa0ac42f485fb0cea0344191849f029206d429d50038c26263c25a9003126f191c49b89aca01314dc29c84c5090603cc1e683c7094d24de2d3859b126e267c2728f42a00b1dd43c45003896a13f427d807f00fa0204340867d068e0684158848b0c0610dc2e285bd0b92254431a86750bba0ca40848905028a199418f81730e2e30dc33646d980fe020c27b84b112d1184e8018905200a211436c866b0c2601fc0409009113a3c54464892105a63f84190870d0da540262ef86d8a0071b6430986750676400a803c2470b95401636c86130cea0d0c801c5df11391b66309807f00fa020436c850b108a3ffe33a8343067a232444e890505a60c8480187129ff70c8448246d98c263ffc4908ffb120a1b6433a4fdf8cda185c32b46d980fa02047ef833b0db2227446490038df209a40f388749ff73fec332807f0102400a7ffc07f01023ffc4828665119218ec8005003919240063d082d30e1a0c827ffc6131ffb0ce433a4ffb8c7623227fcc07f01020d1c18f835b12093fde123832e9feb1e747f24ff38e8a1d4a7f7c3391fdb24144648fe785a60c82309cfef0ba23f9c3098fe512a217a42f689ab1fe2267a7f2c08300fa3f92309c5d1010602043a28fed133e179c4d586610b76184c3c44fed8e921bf42e8807d01023fc44d585eb1fda22727f8c08301023f627f3cfef0ba2020c03e877d0eea1d1c7f385d10bd217b44d5899f0cc218e43c44fef8ba2020c03e80810a1225442f885e90bda22744d5899f0a8216ec3bf86fd1fdb09a40f488749fd71e543bc4fe99ef2195a7f3c9511fcb125422b4fe3856606941ca4fe180fe01f47ee4fdf867a3f7c28588449fbf01fc03e833d108a3f760d381629fb73e0c3a887950cad3f662a085ba9faf122c3014fd58e8a1b627e9c08308fe1aca7e8c08501ce03427e7c01503e93c3e18c83569d3f01440fd412180b613541ef8f0f02413a760ac80988e5f0a4c1b886bb072e0d5201bc03707e20f74397806c9a9f353c75184031d39353e1f883fb1d3d32e67e78cb901aa353a7e7c0dd01ae319a7e6c2a51f97121c3014fc98be211ca7e3c19305da046a7e0c101033205a40a24fab8bce3eaa0a4c1450292042c27d4f5d81e23f047ae45338a6619d27e2c1a3024915fe07a82c68af315e42bf86349f8712d42804fc18f0609f41c243af8c9e19f21c6c3af075a18d21c2c38d070a19d27dfc0f505953ef6110806a9f770e0433a4fb98bd217327dbc54b0ac53ed606581ba9f6703d42534fb181e2129a7d7c5510b993eb60d6809b0d561b827d5c54b0b993ea62828efc8077096c01d4f9f85a60c6a7cac2e30e023e1e391837285030a0413f86749ed31c343d041d78bd2075a783c4d502411ebe3d781ac850f0a1c1b64eed821e1b140074bb5803e07d25d6c0330d812e9e31386fe850f0ac433e4283850e19cc14141d783ea075c2e647af8f561b8a3d6c0eb08d202aa357c5eb051100ee01d81c701321abc11e47ab8d86043a3d4c66d07531cac1ba43a787520e9c31a47a58d0e3c1a3d1c0ed008a01ca3cfc7a70ed214923cec7470f4d1cd607f81248e33012c0ba8f9e860f1bbc38c42ff85fe18b4183420980fa1cd202ec05d041108ee040823a87bf11f41ef479780fa3e1a3c7cba717591e360c38eec8d4f061c353478580fa3e523c0c6651ed101be02c806e80d70164035406d80b201b2038c05900e116e633085b88b7719842dd45b78cc216da2dac6610b6913ce33184f28ab718e42ad413380fe04ca103c05d040d027603e809c847b020411e413580fe04d21eec05f07b9026603e80988857020c21543db80be0f6a090c05b0241047602d811c823f016c08f411b80b6046a214c083085110b6041842c813701f404d409f80fa027a3bdc49517690b9e31d82e685cb18ec17242e98c760ba2171c63b05c5090604082408637199418d44f78cc613da27ac66309e90c863328320863f199418f431d8cca0c7211fc081047d1db63cb878c8ed71e5c3b647378f4a1e8a36ac7a50da91b0e3c786c28d671e74359472d8f3a1cda395c72d0e55)) (q (ReplayFast.packedGroup 6 0x6023acc341010a021c3ac44259f861fe2211c423084a3d3a44bcd2f1a6e0bb469e48938e063dc2441c88303ce07bc439488390b207a4462486f846a30ea140c28106251d660db817e89df022c04485d90bc6255a140d069018202d40458013011200943478073041a1d641a08df7070e0df40db88a909de22b442c828103ea220c43781e9118a3eac46782350cea230406180b5011217b445a84a9092a0adc745486f811221ba140c38706820224472828089df0d046fb81b7070e1a3c04280870c763f0c33a81810ba2043427788e51112224c44b86651eea140c38148e58026009483885ef03f513be2e882d10c76004c012825503ea0b943838f2711ca198c277866c90df34d443783191c7e331c10e8e4e90df39246e582ed1c7113be04580890a0a140c47d886f1296079c2f48d35132e13bc11a8e4a91cb174431d88f910d625dc33286950a12251c2f6859f12f5236621384f29153236445488e50c760b4c64f82e50e0e19947e1867511c617448394c9f810a021c3c0c10d03011d660608025041a41a46c487c30fb23f0c0118013022a02d403980bf0fa61f7c3e487f9025a1fcc6c98c9f0eb21e0427381bd1bd5364e3e480b5002601cc0438dc10442320a3acc0b5002601cc34780c3004e021c64f87811c0e13443ac8e028f030bb410c8780993f02140438ca318aa0bb40ac8cab06fa327a6c4c7c31f86008c00981150182009410690690fb21f7c16a80870fa61fe4172812d0dfe36246c9870d05da0c7283bc12d20eb26147e1c08b010e3f0a839c5030cd937de042808702fd34d60428089010e34d46fb82591bf141c61a080850112021c141838702fd41be2f78f14a0db12c4770506b8b3e21fa834c0bf004604a2833c68b0d013da631d88d49bd702140438deb1b26056469b4c3b8cca0224043832118763da2832c0c1016a0b2a831c013004a07ea830d0050b6d41563c4869b0c2137c604580890ba617742ed895792ae3eac4a74da18cca1cda6cbc5d30bbe22826a5c66520a934a66948d968d3b190c34e4d299a5236840aa8d4a9b2f365c6f8469d85e2195c34e879a91cf022c04485d90bc6239c476505f895611c27c2c2d31e151e160368f850f09239e7d588e6a0bb0acc308505b818202d41634d979b2e056469e4d2982a2054c6944d5182aa354282cc2a703b2083a82bc04f015541562ec82350f421c3418d41e183be078431a50538ce20b74828c63503c20cd2827c1d1041d4136809834301513d5607e8f54a097020c23e86b2a09306841958144a08f03c4822c19d01a1410e27e8efea08315042ad4fd38c6e3de67bc8edc85370ae477e42418b9e17a421f400d861a197a004c47f0b620a6c06d844d01361aa4376872d085610b4004800d1fa604bc120503f8ed21e9a81ec0890552034281dcbfd1e0617a42e55039821205327aac05b1ea93d6e7ad8f80a06f072c7c05035838e096c7c050338d1219f27abc6510c69047e0c38f57023d40c60d0832b05520db2817c32b1e450b3613e80e901550b1616680bb058940b6793872485030a141408288a0570d6416b832ea05302940c150278b52166c54c50258d1e19d2811c1010289408636a8764a03f0f0c265501d8bb61e8280dc62f0ac5406625a84c4a02f03ac25450158bde19d2809c0eb01554046168870705c53fc62ea8ff0a01312d4264500380fa02048054ffb814a3fb609f81809fc312d41e684c8987b0f1c26549ad8f121dd42dd49ab8ec61bd24cfc711131f3c9c7ba497f848e3c5a4a8c1b70725248621b84fa920b1d9429248c9827e13f23ddc54f005d184e3c9865686ef0ddc344898f010601f430987130e8a23243dd8951113b1254422c5dd08ad1eee7f0899f11920ddc34589210d12263c30987150db61b64422870d0d0e26b431b866f0f7601ec03f808300fa24143d085df0ba622744d580a5187a25fc21b8fab08e6350c12283bf07a204f40174c3d9fc2267c46486130e2a1d543888f2700fe020c7f684f70c4a3fea482c07f0106198c332866112fe24144d58437027e30f2464c3770d0e26b4344898f0a12254446483cd0b36267a464c3770d12263c281897f096a184c38887951e4e1a1c4d684c9098a043426d88c920060b927fdc3cd0992043417288c89fc30ddc343859b135925a608984c891d3153c2a6802e8db3142c7f046138c2625fc1bb8687135a1a244c788e90f261b6426f896891d30ddc344898f00fe1d3c7c189688db3184c4bf8fed06ee1a244c785030cc61a1c4d686370ce23b74474864f1ff618d4804890506c61a1419785f50b8e26ac2e990050db1402603f80810642400e30d86569ff701fc04082cf05ae3fea7f6c3770d12263c28186630d0e26b431b868b124219bc03f8083095e13dc3ab87550e9e1b743d387651fc217742ef85db108a254444e899f014a0f344b484750a1e137c24785248c273fb44d584b520060ddc34389ad0c6e1a244c7868b1242020c03e84fb09fa10dc4a884950bba115c3a487450dba1e247f086650c25400e1bb8689131e14244a884371fff12d427d4fed86ee1a244c7807f01023ffc2858845096a13f409f8fec9fff0ddc2e986610d0e26b431b8689131e1a2c490807f010602043d387a10db61d8c7f085bb108a188c19089051fdf04fc49bc4b509f921d631584fa86ef0ddc3ab87170ea6) (q (ReplayFast.packedGroup 6 0x348c1fc8d18a11b19d4845c467094d41ce0e7806700c241cc68c83ef09863442844c0c7016e0b1a843c13f05ae0cc2703c64f1c0d41ce2029073039d255e4ab8f74a0e7019c1fe84c31d8d1626839858907fa0fa406480b700ce018425584068b1341cc03385891da1420630d82e48b1316242d29081133142163c987011159420e1768ebca10313844af4dbf8816103476641cf80ce073c6df462780ce36646d1817b0c4e34aa83fc3e91b81073e1fe81ce8237054c08d462782a61efa0e7c061190107360e781cd0c4d41f626887eea07b12ac63e45898a3a169481e85889a1f0fbc68745898b4a125c2c483e9019202dc03084ab09d6348283dc5490ac941e61a08314a0e70fa42d284ea8b13162424b83e9019202dc03383fd081a101483984ab1d9941ce06480b700ce130c2558ec28b130ff42c450718e020ba22c4c49707d2032405b806720e116162c486290b0941c62558dba9d57031405b81c084070fc4755417982f2029a08dc07d0062026c35686a90d461b24359806b0406046a6f9d0711be605546a6507182b205446a0411f85da0a7408f503d89c613744b8502b8be2029423a50298f261c041714faf880233f27cac06700c20fd463c4ea980ce018c03083f51929169674b85a509d23df43f2440187ee100475440918c960c2c04847a5861a1e9274bc6471d2d3df624b87fa9ee70b447ca4037873600da7aac06700ca018466a8e41044639a23b7c76f05c53c7e3fd87e509ba1fba789c5e90c053b4e15d89168b4b191c2d28e978d0e196a746c5730ae23b4a745c3432051396638082e48b4b13a432380c9016e1f1425587e50b4a3366033806507fa088473c45a580ce01940308d1519b215cc2d28e4b900e374c4004e49818e02dc1654e4786b60ce41ca4e3f8fa23dc43ed4e0780ca018c1b182d7061137ee3238f1e87b3201c3f283d90fdd37ae10e82191c99374e03380651b9715242c34dc580ce018467e821d1d2d370606480b70955367e148805c833f067c0924d9594fe137c5414d93819a02f40e04d8988c60e9421f4d5581f6055409a4d3d8c9e19fa69ac0a71a5f0cf433a4cc7876618d261dc3d300a215a24b7c171204525960dc849f0a7523b624585c507661102473c1b10a75238e3c487750b69237e3ba875291b71d8c37f48b582560c72437c33920551d363a681629097193433e48438bca1152413c6911e25208602280788fff193c1ae90668fb319cc3378f728f9f067481e477b8ce605fc0be804b01551dc621b84728cbf15242b145298e8e1dc223bc5090f3a1dea211c5f70a8616d21e5c3430be2029414443bb87760f2c0174391809e02ba117c08b01123eba0fec63b112504c6140813103fa02441178231935e165c43f41fd826207f4117c5a90b2621da0fec13103fa191c43f41fd8b2e191c4d741318c9a023c098859b0b52169c439812f10bd04c61408091011e21fc2cf85ab135224fc097c5ef012b15247be40918d1e1972047c08f08ee22d4488408f85020244348808f0c8e139c32f408f81221d643ec808f05022294427809520ea22942ef8759109e0b540968507025e21bc4d9412f811602140448fab0bd226a423885cd093a154449f858f135d0256042808712b6025c7e18529130902463ec82d5011e0a04045808908ee22947e189850722256c04888df13650246047847705021f6416a839112b63f0c4c288a50f7a022c042807b0026022401280871f5626a446a81fd03de37ec6aa8e591c8e04bc0988095012208bc11884228a5304b469d4391933a030c05a808b010a0e444d985e9198d0e467e189850a0622947b485d9046a3f0c4c286650f12352c61d86f9068e1a2c096884f068219d41c885ed056623544d481ef04c911de140868f0c8e1972212c7f90a1e1ffa12ec0250419075e81f8526811f0a043e7808f0a5209744138fc311c604b40458085002602240438e0d1a7608d404b825b11da236c0eb8dfa84bb41a414087cf011e14a423b825d084913be2cd897a84bb18dc0608085011200940438507025a0b543328e0d1a76371412e866d0e2e0c74176820d1c0111de7e1883d08ee0a04045808909de20cc2cd88431f56237c42544ef8bda13ba23bcfc3107a022c042882108ee14144198473079a13be2cd884288ef11dc16a86430c6e199433687370e0e1e4c7b882e509de195c0f1810d1086136c263862f0ac9237e11a84271d1914a63ac8341011602247e18977118a3eac4cb82351d1a109c4a583538d163e92047c7cf011e0d4a277c1ef1ee111de045808908ed0d4e1a987c288ef17642f1884b1f56210a1a9cfc30a3a18dc3328085010e0d040c0810d0ff2140c1a9866d0e0e3dd43e94353818602d404580850ba2179466384ee86a31794277408f8f9e18dc332850b011e239c3d08fc31e5a238c0968f8311bd023e83482810f9e166c321850b0c6e1994045808500f6022404385df0f4e1cdc3b487930cae137c047896f1f562592047c2d50a1608d46a58e0d1ba63594746835306a2023c0a98f5508ee11f42944d279b3e36540a98d26998f11cc23883c30955228604580891141327e17289578e0e1e6c32b48a18bc2175c44d8fab114123ee2e8867491cb02140448289050617bc83148cf89ca13123b7c76f0e0923162cd8804916b16a442d48ad85a20b92454c085010e) (ReplayFast.packedGroup 6 0xce419d827684ff14740bc803d01ba031c06280b700ce00740d681af029e05641b781cf1be60514104833b064635e41b88277858635ba104c067007a05e40e7815907d2082484584051af9082603180671a6219d46c2852f1a42360a0e7c14f016e0044054846908c2073c05b8011015211a408683e9099a132a0e7c0b7029e0044053815101ba00cc062806700ca018c02b801d04ee09fc19d81451c3a37f47078e1b1c06371c1ce803501f2073c350417982f21fba0e7c08103961a4a0bcc17900c2019c67e85a7102619642ca859d1c9505e6030806700c6325468c84cf1a2d05de2b1811b8c5e132201ec3e9019202dc01e84ab02360f7c0338061023f1c7c68683ff1a2900f61ef811b023e073c06380c500ce018c0308057003e14640bc838b0d62343465b8c9518f214c40bb81951a2a11f423c8c65007a036c2288f0519e20a44104860904aa096468d8ce50b7e093a358c06107de32d4298871e88fb3d743c182790e310e2e0bc83df0236047c033806119fa33ec65983eb0a6234020bcc5190a3a0f7c08d811f039e0fa40338061031611f46398cfd19f612041f58d0107161ac462f817909991ac635880c9016e018402b801d00fa035c01e86bd053a0a5c2538cf919c2112404d814f02a64124654438b80c2019c67e8063191e1354240838a88fb14641ef811b023e073c03380610e66343423e8c78899b14bc397867488fb019c03083e907fe3454297847d18ca1cbc33a8179a12605e223ec06100ce0ffc68a852f03160fa406b803d08fa133433a447d8192031c05b806700c2015c00f84a7089217c42f4845f049e344c672847d052e082412c82c719e11cce08f811b07be073c27389710c4d1cbe06480b708d6129a38fc3f51a1d189e031806107de324a266c4cd212914ce1c48fbe8a330f7c08d806700ca018466a83ef19a50f7e20283de899b139c83c417782ee14ca252c5311b81100e2058ec287bf019c08d83fd00ca39d411087c48237047c0e7811b07be0ff403083e90986032405b806318d63e5426a8c7d094a139c4af43df823e130c1ef43ed80c601840c5819519090f7e0e7811b07da100c26683fd09aa065428e848100ca018402b8c7d18de11742b98c7b07be1ccc3af8518899b018c03083fd18d5100e1f6811b07d20ff420144079c920e261c48fba8807018406480b720790fb61fa811b80ce046c1f68dbb00ce01842058c7882db05b40dd43ed8986047a08dc3ed023e073c1f4907f0986019c845852f0cea14c406280b7003a00446d1811b209a34ac27386270fd241e43df8145012e0cec3e5411b80c2019c63c80631b1e03740ca80651b5214740628057089211742348db91a56020c23e8031023636642018149029e3eb2201c06100ce31e406e80631b1e01946d480c7016e015c18b833906760c8c1648db51b620bb4397411b81ba046a1f9c70705d10fb608f81cf00ce018c2618db30812362a1c5c71f0a310e0e3208656823703f408d411f823e0e0c0338061080d0e0e1fe80671b7d047e1c183fd070641fc1f4806700ca047c73d8da908060fcc63b8e74823f0e0c0338063023e0e162068de2823f047c1c1907f07d2019c1c28db11a9e0fcc63b438585220e0c10e80df039e06541c5907f1f320e141f643fb9e7e0b921f6c3e900ce36f475f83f30d1214e433a837d0fc2032405b84a70be242721c5c38300ce047c0e7806500c60e2c7588ddd1cde3a6426a821d10c90e2e03381cf00ca018c1fd8ddb1cd637141c2c4cf10c90e0e033806300c2340c83f8383023e073c1f480c9018e02dc033806300c2004400f83f3070a33dc68b8c9b09aa129c7d3866f0be217a42358539122e2244127838b18d10e160e78383023e0fcc1f480c9018e02dc033806300c2004400f84a707da33c464a84cf070a19d429c85f10bd211ac4488917049e0e2c63243ed816e0fa406484a707e6018426683ed18ee33bc63183858d220e12631c061018e004400f86750a7217c42f4846b1122245c1278c6307170e2c8484c77a1163e9a1f9c67102ee14e21c1c11f039e0fa4033806300c231c463c8c7318d631fc26a83ed18ee422c1c183859da621921c1c0c9016e12ac3488675070614e208fc11f070a0fcc1c08e48870b19c433983e90192031c05b84ab0a720e147df411f839e019c0318061023e32ec681ccfd191e41f46814cbb80ce018c65d8eb11bb6348626787ee9977018c1fd8ddd081313543f743f380ce0fcc20483fb07ee3ae2204ceb108123aba08fc1cf023e0e24724497189aa257e2d389708f7310142068ec4823f0fa476385391c920fa46e0837b1d9a047c78f806300c232ec6908c9b0a3e13544af411f89020194031805707ee0fec71b8e811bd23b0406e84d50f72047a766c3e91b82019c78f8f7d1d993b1e33a80c9018e031405b8387038214dc7d885f10591073e84783fd039d162614b9034839f073c2c490731d8e423a7afc2971ebd422e06480b72115427615c87caa11b0acc10e8f549d8f1a241f480c9016e019c768840308123b1c767853902ee423284dc1931f3105de00e801102ee04521f9c06700c233f468183f31a01423e839908ea1330cec0a24179816e00440bc509786da341a6cfc2171b3d425600e80110229424e00e801106860452848c25904be330248bc91705722242847c06700c2)))) (q (q (ReplayFast.packedGroup 6 0x1f404084690bce17bc2f68955111e198480285b9084616ec2fa83770c46193433f840908f33b941334409868e0ae448a8d4b081111a6234863b0cde174403e8081129a17c42f488991346198423c826705722474802866100fe020c04085b9084616ec2fa83770c461e84326870d0cfe0c841ad88fe88f31984772446988f211a42f8859f10c111e62e8808100fa07bc13486f71e4e1bf431d82e30c3e19b2234c59f10a110261ad88f4880f215c20382b708111066262862b0cb5101e42b8419119a179c203441990ae1064204c409110111461ae8d3c8833174403e808108321dfc37e8266883319bc2e88083010210362dc84230bea212c1bb44098bde101e2cf88c2880b00a400a81fa88070cc419b833b1e490ffe7f5865687f318c42c343ed8a96179c2b243df8c660c121ecc48b0556172430143af8d121a021d3c59b0b2630a21cec5d30bba176c5fb421d843a35446fa43718b3a0dc21cdc59d0b2a169c61543978ca215242c04387870e0e2e2c985a9155d0e1e558859717c50e161b88be10b522ab21b8c5ab0b4e2b321aac58b0b3a166c5f1429d97c2164c5ef41f983a607e2142c635074e154c017426f86720cd212ac1d91e41073e08584f9029907161d7836c8247041c09141ad848e0a120c9c07f01fa06347a7417985a23bba06fc4a9083100f606480c71e25002e01e81ad00160ff4031806107f2326a01ec00b07fa01840d68063007a002c83f83f5193100f600583fd01be14c40318061035a002c01e83e9190a32741f6829d04ee05e4137819318a505e6240806300c202dc0088179209a073c649844908c2320c1cd8c9701f6054427884290e7604d20c9c06300c206b406f800b053a09dc2988c9d07da321401e80c5003a00e406b83ef1926064c12a834306763a740a286a9097e320c36790431aaa13c464b419380c206b403180651912002c2b984810326031c05b839d190e07141c58c8c853b0fa4845862681bf06b406f806300c23aa464c41ad81be06b2148c16b015106b60d6800b00c21fbc26a83ef1a2109fe27e844684fb139c2d241ad835a0fa413e851d09d609f428e85a484fb06b43fd84e7102609f41e685a1100109f600583e9004200441ea83d90c9a374a0e2c1c51b3d09ee81f852c84ef14bc33a426f80fe01f404080c7018a018400e801f04de315462d8325049a0d0c0a2426f80fe020c05b80610022073c8268461195d08760ac81511a8d06b606f81ad20fa002a10cc3470d0106b60d6800a84130de429687690e5106b603084091a45064e030806301be323c00587ef09aa34120bcc0c9016e3e8a06fc3fd0015026622e84a6806b065426a811c801702640bc8067001600d41f480c9016e102c7a58eae8133018c033800b1bb63ac46908eb2801700d40bc80670132002c06f840d1d45037e0058193007a05e40d6810d00ce36fc10c840d01be019c03280571cf63b241488f650d3e082476842199e723bfa104c195209506b603380630709002e1f4803d02f200d42528099018e031405b806700ca015c0d680f90f6208241be81bb029e102c66c8e791d423b3c14880df1eca065434f800b0d8e1b3c35982eb023a14541b681350fea04fc70f4209835a019c032840b19b239e47508ebd0522037c84d41ad80ce018c0d64193806a05e403383e90f72129404d40dd85720de204dc405080502661c38e48806b05e401e8067013638cc06e8e31006a422413e8406806b019c0318dc901f2019471480331a9a03540c982090d5a026412a839d1c4a1b0401a42098326019c0318dc901f200cc3d5419380ce353406a80631b9203e40328e290066031c06280b7003a053c6f98145062e087471a8193053a0bb47e38f990d9a08641cb8e2506aa0dbc161825504da0824715421d803a03140a28317018e02dc033837b209238ac7c8820980ca019c71481cb052e03547c086f10d463ef206ec1790136019c0328e29043a1f1204dc17900ce018c04d820904ee03740c381ad8816378206ec179007a019c032806301ba39e46f08ea104de3d9206ec179007a0374019806700ca018c24b81ad0dc61a8c361827f1eca09ec6e8427f80ce018c6eb827b81f2043a13bc1790816082404d8179007a019c03280631d5e39e46f080f91c920dbc1bd90831ec509be07c8bac8413026c0bc803d01ba031405b806700ca018c00e8011029e05640a882771cf237846c08e1f030e029c0a28255062e082413d826f1cba3a3c01a81c5052e3d6a104c01d018a051418b806300ce37840328e791d4208247b2821d1f321a7c75e86ed209240dc7474277881605e2104c067003a0a4414e82971d36412474341cf818a02dc00e801102e64264053409b80ce018c04d81870316379204dc3e9019202dc2558179007a0374019810d016e004413f86e30d4601ac04d81cf041241343df80c7016e019c008801f1d160b1c0fa83de8413073c351803300ce019403182091ba203e43d54209839e04341f480c9016e3d9426687bf094e031c05b80671d1611a41638d4e813700f4086809b030608243df409b82f200f406e80330dc61a8c37086ab07d2032405b827706e23e6c04d43dfa11a3d5401a8e50873b00445da438b87120b0a1b8c67300ce031c0328d731abe3d942998d6e84ef031c06280b700ce019400e814f02b237cc6af81451eca) (q (ReplayFast.packedGroup 6 0x49418449718a0625c2647c2d7066d31be1598c6e991b178c39b4a8983de07ac5444c878a9e1e5a641c20d0b0d31fe2ec87a698fb08b419a461385a21e2c3094c7b86b61a4a0a0c14106ce13f431586808f77188c2da43d18ad615941e887ba98ef18c478e4c639726318c5894c7383de25a64b48edc98df06941bc4c698c8e19f2294c4590a52156a631c1ef18ab0b4417143b18762331a1f9c3f30cd9314e19c902497c7025c22c4be1a02219b25efc33905ae0d641984bc38c5613f25d6c2d117591ea60d387a8976b03ac0544bad83c60b8a594c4bd028613f2557c62d0b852ab62418440935b023414649a386c626563278680931f18ec7f449818756122422046938d261a024b8c2d109623bba4b6cf17065e06840a34931801624c24b4c2d12051238e33085410baa238a4afc4b5088d1f3e3e78656928b0444017493b888e120c23a440d811600bc08a840c924b24ec4928a2892772f9461384dd18190f3e1e7896892730cfc812493582020452492c4e309c2301248ec6870e31245e005893a91a318dc31d88d08d87190436149058e9e241247fc10d05c9008601088fe922b3dec32b490b8baa3f6247fc0c9088d230e1b188c291eb1a2442548cd8d1619f2461c64f0d0922867988f9e9123199431d8f848ef3263c3bc488189160aac440488b874a158a440c253005a111a1ffc63f07fe108a43cc3c50cbd21860f1856887b30d6c1ec48518a92214242bc1a702cd214632485808ff73c9c17447cfa0e21e4a3e5c8ad205a0de23dcc01903f50f6634583d88f573f9c7988f708f2f074c2b4478da10a3b721fdc3fb1db91e1e1e8878383e615a23bdcf2705c91d9e3b687788e930664068473b8d2a1cce79388ac8dc318e4370472f834e058238fc1a70a5a40840b043d98d061a0432683d88e33191c34046e18cc2175437046f18cca4002370c54113591b3e2ed8c2c8d9b19943308b288d87137c7f446c18bb6174c5aa4195834e09ea090c19502411ac614c8f0e880718c420141ad8bd606b2151c2a3208d1ab62ee8fe48d430cf47fd423b853208ea313c0310f2d067e2ea9040820f041c0cf44238ba6108a304c05b0f19170e19c8f1a88a31a2c228452f8bca228228cc5c71e4914563438f2e899f0a9c77544a58a0614244a244858886110425a840d874a1322204c13f09fd101e09f84fd0c660cd2164c07f01023f9a120c66f099906d624a852482c70434264415f880e057c0b181b5081a102433785d1010601f412087490e8a1bf431342419fca115c12084ce82c7102433785d1010601f424282c902c6179c2f5863b0cde174404180810e921d1437e85150f12400c252867d0b7a16fc623451580fa02044458533123912160b185e70bd6103420484490cde174403e8081099e12547f287490dfa1a84297867c82c7103420485d1109224940b184cf1fca3f5436c4163881219bc2e8807f010601f428c85370a72123c0d284571faa058a0dacfef081a10242248515099e06d42068515099e102431d866f0ba2020c03e89810cc61e243a282c988ae090624785190a6d06d6337807f010601f40408241091e14ec0da85bd0b7e35a40b58e10836b19bc120848f0a7606d42f5867300fa020433e86830c5a18a41b282c9090a0cd43588d6d0c12358a242c07f01060cac2e18e230c12385a120c5eb0cde01fc041807d0d5a19f442586830c5a18a4327837706ca090419585c31786350c7028e211c4615dc80980eb1c3a00443bd84850f9d09061bb867300fa02042e7833520761ac46b58d6d1ace120c2bb82411ab200b410a46b18b9e17ac337816b0a76120c809801904811ab62f5807b00fe020c03e80810b7a16fc2fe85fb1d2635a4708901301d604dc00880d08a2b103420484490cde174428e84951fca1d043a487451e5a1bf435685150cfa1a862df86a08d5b18ec4c086630f111a86041807d010216f42fd8e93202e35a228ac5d100fa020428a85eb0bce14be252826704d20ae40f7891c8a2b020c4b68bb71301057e203840d02be133c20685d108123f943a287490dfa189c36e85150e8e1e1c3b384950a5d189e2e886590c4e17ac48546598c7619943c446278c7617443c486651216179c32c452f8ce619bc1ad86270d020694315862d0a5a3c6c26d8169098d1456206863b0ce619bc2e887890cca145429785e70cb20d6c34186810b7e1a4e316832e8c4f0d6c313465980fa020447f8533110d189e339866f0ba21a0c1ca85f520b914be339866f0ba201fc03e80811092242c44f816306b63f8c1334515881a17ac28a859f10f1057e203840d081219bc2e8807f010601f428c85370a72123c0d280f3036606dc22b87490dba057c0b1884882bf020c03e85d10812123c22b87490dfa1b74224807f010217ac2f380ad0a5e04340af8841103614ce0f782688a5f01fc041807d098e132c79c8edf1dfe350a28cc40d09ca139c28c85e70a5e16742cd893c8a5f24d42d389a68a3324e42d389b08a2b17bc2f589a2899f10242e8808300fa02044ca85eb0bce22544c581ef04d21bdc37a86fb1e4e3cb43a38459076a133c26484f9821a0ba2267c07f010612bc25a84f712e913362728536894b193432383770b26228a234c1b70a7510362e8866f01060204234840c88fb074410644698ba2198431d9004881318ec33785d10106) (ReplayFast.packedGroup 6 0xfec00684c9021a044408980211276191c48e8c6917ba0d945c18635059e2bfc5184a398c763c2a518c63b05ca1c1c517866d0cc61984523493b804200343b383fb15fe24ea4f2caaf1b7524ee264810d098a136c4f2863b05ca278c3838f270c2e1e6c34a8bed1dba24ea516c35b0725285e1ad8d0293cb18ec30f862505a224ec6598b7493c718ec1728c9f1e4e2fb45f88694804300342f684c902260cf4010400d8ece0fec19e84af0c5636ec6cf8adb068e0d9c4f1800d09822d840958aff0c7627945d78a2d142d279631d8aff145e28b452389e50cc20a6a516c6630f423cb47c184f7147e109c5164a2f8a12140c51749e39b3e18bc257876707f618ec4f18b7517da18ec57f8bf10d2a3c9c58349e38ece18ac6dd8d9f07f6278c50acb5f09be28524f1c33d1462137c51f89e3145a28e42848d7896c704ac5b0c17d0302039c0e04b5f95fe18ec5d78b5f0c862ef47f44b5f975e2d8c5af8b6116d22b7624a8adc946318bc3158b6f14612b6e319862b16c928c657f893b1462158c56d866f04312fce1b98bf317d20ae45864be99dc23e0c5f44bf385722c725f8c6630cc230725bacb8b17022dd45cd850f1de92ef6331866117792dbe32186570f261c043178b079b7e315256ec4271b052b6e31d898f1dfa190415c8ada9463198c3308b88928b1e6c7ef493b8a12140c5b748c38bda158a3cbc93b08e51d9e19e82d706c6193c1978767049e1e5c0f0476786c60b5c19782ab11850fee7f783fa8a330a8412743fb87f60cf451884c90226251428c473b8c760d6c6dd891d0d261a0c31e864d180e304c6138b9317e608b42fa876718491466264810d0a322bfc31d8add123a304c5c98bed0cc61cea56ecaff0c760d1c1ad8bf10cc22b7416882e50e0e1c04336872319760dcc15c8b070a0a2be25c1c54d0a923c34301494587f617b46a78687133a26644a2856294630cf4315863314622d96643868494632e0c19e862b1b7636f4317834715fe18ec5f8866115ba28c45b2400d8d0e00325b2c2d10cc218ec33687071b812b766a68add05362d925f8caff17e22c446088bc10572198c7d44b8387f6353c3438a508ecf0b4477484b10a861d9a1fdcfef07f52de6345835b1e520ccc155867e948719043218b788cef0b5c1b1864f19f20c221fdc33d085e2bfc52184c509b614646be86610992043426284db0cee31dc1fd8d4c8a330b5c46183630c9e0cbc28c863494870cf42178aff0c7618ac6dd8dbd1b8a132c0868a4f0cc22e0c16882e50e0e19b4518ca430a0a28c26e2c62b1b760cf46de862f085e2bfc26d8d7d0cc22e0c63b86430cae1e4c3808dc185c636fe0f185669b7b18cc4618363190f0cbc1558c869b771a2c1ad86809b731e847968ee09afb18ec5f88c111722198c2828f788f2f18cc31789a306c619bc3cb832e97072e0c6a68b7115ba35e45b24c878c6618ac340832f0cde321a63bc63b0c360b446a68fe8980b2fc46088bdb180a14143318d7c885f0cf42f68d9f09920f3c010c02108e605bc63b40218bda00842178f771e8a111a6cfc5ed2035363e24a85090f3d362e1e68d85874a11025eec2dd0a9e18d2589c63b17da2fcc589884317b9106627484189b07143c4828bb69a2b174c68a4d81892e2f2a57fc5d315fd23fe257862511fd210e3c484270e8a124c4214d7d8c8213844c74d798cc218ec2ec87a11e5a0ae433b8efd095e18cc1a38ee11adf04ac1984d6d8c5612fc32d4c9386b20b5c64949458c5e153c2a68945099135ae0f382e298ef158c63b856a9acf082c6aac5870b0635462468f1090f317b443c4d4f8bda34ba47fc8ff099135365c1850516e1352e0ea81f49a23192c16b833d1a21351e19e86f70e4a0dcc1bc8347034a0cbc0c1822d011a099a3c0c5ed079a197a173c63b0d2a1e2479386f905ce09a404687809a7b0b5c1b183309a6b0b5c1b1832e9a63079c62a4d238c86263a690c7370e460de268bc495012e115a68ac5df16393446198832f026e04ec12a8c92850b19341424c35812e30d2687c3a508892bfe2ee85df15fd31ee2458c698d0e31a21ecc33907b21a2c63d4b178bbe176c58b46778992131408684db0ef510be264808b019e02f4217848308ea012c69a80a70ce204440b78f0d20a619dc7944cf78c82263a010c3cd099217b401086310a9e0ecc6778447020203342418cf7028d1dee3bd86170c3e327a686c68b1ff9187630e8788985f1b5c36e8f270cda187c1734be58c761b5c36e8f270cda187c172458f985a2f942c78c2e8e5f142c3974bd189be138c5e8471f8a161c7a5f5c5090a062faa5f6cbed0a0a140c5f94bed982614245f64d0386260e4a611cc190a06308a5a2cb3d0a0a2d1267cc255065d33de04583cf005e0e9423a816f099133be19a83310552093a670cb470a062d323bdc6370ef533665c685031709331e31b8fe899772ebc5d8850517712ebe2818509175d1f3e26d810d0f9d32d632b84c90f26043472c4cb38c6e1a5479384c50992136c0869081131d326e318832e82c73c9c3b582e702c6156a53ec4b5098a3ce41d2805307a91dee4c786950c361dea0b1c3b502c529ae53585090a1629f2541c10d1e7129ae5f7850d150529a65348b3d0a1a29aa534c5090a1629a264cc4b500aa01442644c979e4e3152643cc87049d325631685869927))) (q (ReplayFast.packedGroup 6 0x2fc431c84af0a822d2c60e44af8d2a1e9c3b687551f062e2a22ac63917262d7c631432789be348a172cb9b15ca2e045838b8a83db13d437f41e59fe61152007c905126212bc4ef800d03ca2fbc5878c210bb2262c4c3814f062e2e347f78c0f169a300c330850505a228e42588645001d07964ef800d095e07944988b8c83cb277c00684af177e2c3c61082b9064e303c5a682d10c7619844c58987029e300c2588645123a0d1c1b98f730e461c840f281ed0e121c043c582f105ca151408b8eec864f277c00684af177e0c9c5a644af93be12bc2cf8ac68ebf02cc3af8516895f24142574725867a00a451d44af923a0d1c49889df13ce1e9456085410baa198415c859d06e62dac5e78b350e4a07bc2574ac18b3a2eaa55acab50a0a2b025afc64505a22e9a5a2c08b1e992d0e1868dfa895f0b4431c876d095e058a173c1ef05a20b9a3b6c2d10c8a1db213dc49504f52cce1da855a962f15042db4aafa0a233ba510c5d3162d11e615c847893bf24144ef49e9879e0ef449d49df96862ccc3438d2f126200345b189df064e18ec2e88a2113d22abc2818a44955f289424b8a450cc62aba510cb450a0616745104b458ba216744f081ef0b3a2d125aec6630cc22c2a5a2cb450cc619845eb4b458c761a547938c5514010c9e3438d2f0c8e0cf409f8b450c660b3c1938501066611941a3817f030206940868b5f06e9277e5b18b430d0e34bc2e88931001a3fbc50c89df0a0616745d449df977a277c31d81ef0d2a3c9c17182d10b3a2d725b1cb43001a27dc2ce89ec963f198c3308c16864f0b741938b1e96bf40b41724b4b9de23e0a583cf830eaa2c1a5a2c33d19de0cd425a81e0968724c43d24b3f89160ec42234b3b884e11523d2c4e90f492cce006833d16652ce616884b11f2d2cce34385f30ce92c7e28a82ab049d2c4e2498454960f198463f4af98bea31a2557c2b9155d2bbe07981c1019a12a2557caaf1dfa17d41a3851495d71c8c7bf470b88421c2a557c2b920a913d679684f495232bbc2d58a8c948f0d1c48e4a3f809e060250ac4950c2127ee12a89e385ee0cba498c3631a2100861ad80208a8f0b4451c451983a614620bcc5490acd03ee19e8930801f18ec33186951e4e315401f82d10f4e1d540bc85470cc63bd43b68ee10322151407d800e82671984691400f82661b4400749319a7a04dc09d886f04aa193c64949258a923d5a30dc9450e0e0b8c30f861b1fd122fe168864305dd138e19e83310666138c16e842e8ecf04340d281828abb021404580b50186417a271c0870036278a217c925155d1066043802519dd049e2818766801b10bc20c83c1079a3fbc1e9800d0d0e191c74b8d6d09b62f7409388c1117e2aba217c419079a0f1c7f784a307821114006893109d610bc2718ed50aba2d6459f8427169524c61fd8b528abb15742d3893089c7125424b8b2e885f10bc27184dd168510be59c84df166110667f7842f0d0e10646a7800d13ea285409349058c8e36ea093c12713de12544f889f31b06109c4fd47679f06143c482444398f6110a217cfef085e1d9c0068a91147e049c5238767001a287c0938a3115fe331a51fca3115fe28fa56ec12b13c92a463c789fc948f2d645a58b3f15ba2d0a521c5430bee16da51fcb4516a6290c6634a318cc619845a44a1f8c86190458f4a1593da13744f84931824e2cbc5988add16652496063824e8f1f27d426f89f08e770cf45b08331033a05f2312c5a70b522a422aec5a7166d0fee2d38b34824f14242818b3a801b3fbc00683d307820cf409386870c8e19d42ae8e971ada18d42618bdd05be22a47868aaf126231a2093c3fb024e00341e683c715fe13ac33b873b124a04343c7844b17da18924f1c3310666022449d478f821a19dc3c78bed021a2bfc312cbf10c76189451c478f95fe1dec28485030b4e2f2a39dc4eb09461e3c50a83111766125475c43fb824e00341e683c7076a1cec1fd4931818e374c301473b867a13ac33b8925021a1cec27089308e771a2c5f8873a9263290c57f8a4f0cc231dc4f14925898e210e3158dba87f72bfc31d8cbb177a2f045dc8bb115d6210c5d54127801a0f4c1e083cd067a0dbc09386870c8e3a5c6b684c317ba22a45188eab155d049e00683d3078e0f041e683fb067a0dbc56d8aff0c7613ac33b81271e3e249449d866108962fb433687a10e561c1c7968a4915f20cf426384af126235bc5f4493186de0cf41a38a468897137c2718a1e824f19dc1b7831109d60cf456d844509462bfc31d8eb71d723134498866d0f421cac3838f2d0896245c49d8aaf0052049c51f8af9821a0b94312c62505a22dd251fcddd0cee0dbc19e84c7095e2dd451f8ea7148f2fcc1b38b62947f0d1c176832f04aa39ba225c44b131d24c628485031b01112e321864116fe2db42138b7687f70cf41b78adb001a0f041e6844507a60f1c1da893112760dbc2518aff09d60fec33b8661148e0c442708a431d6e3ae463b8657131e327c2258795021a28fc57c4adb816a02fc0e08df6955f0cf449d802f147704ec6774677867a34f409d867689c3288c2708a3a8cef0cf469e8677026e0492523cb13182528fe15c8d4694630cf4454818302fa415c09d80b7005d24ee16e82df005d0fee6028c26801b3fbc00641b58a1206d2010c333066202243168b78801b) (q (ReplayFast.packedGroup 6 0x33aa1b3c4bd09f90b9610f8229199d0a161a18247080e152c2f582470b9617342458285111610fa142c2850a9617ac12385cd0116172c1a180a50f0e0f2c21a828b054a07c416580b701e200bc09d817e850b17ac78a41378bd6209a07dc4bb0881007e006833d003e1a4433a85f3026e03ec1424137801a0cf43488675036e14f423384c50c660d6c09b4285801a139c0068691036e0cf450b401f8b36007a124c13f0a0102865248505146d007e050800d067a1a2433a85f3003e04dc31984c7098a0f3c1de846709c605a429e4137801a1a2419e8419026e0cbc1428249055619fc31584c5079e0ef421742858b860a1200fc00d067a1a2433a85f30142007c31984c508ce14da00fc36706ca003419e868908320a1400f8cef064e05a426384cb0c560f0c17243278d1214e2172c65b122d0a16344800f0a6d028600684e709ca245c19e86890cea17cc142862d01421a020bac5410b6902861938633119218b4344833d06ca0d9c19480a102ea11ac0bf41758d123d9c0ba82e50cf90c9e319833d115211520bac4c302ea11ba172c48b16890a16006828509ce13941d7864d06a90a1600684e7067a106434486750be6139448b849f001a0cf420c84e509ce19dc48b86890cea17cc09b8365001e0d1c3ca82c503ee1c9418881a50ede237c1d482e5079e1324142835485cb003419e841909ca139c48b8137001e3fbc34486750ba218ac25f83270cfa0b942c743a987521dfa3cac00d09ca0cf420c86890cea17cc27389170f2a0cc40b4849f826e1a2419e849f001e14ea3cac00d09ca130c26084e7058a07dc09b833d08321a2433a85f30cee0c4448b834706ca003c3ca864d0a7606940b48175066a11bc11684210b1e242c3bf872b06ea1dbc46fca8916591e56006833d083204dc0078689155e05a429d476f9c9a183c72d45c3803e093a172c5f5167e2c5c1728c7c88d719d4235853a89eb13d43d04137867a0d9c09b8330893f0d9419782ab0d050c9e344867d0a7617fc0d842e58d12003c237816b0a75003e24f849901a10036172800f001a292a173c8df1dc1003e172800f001a0b9c6168545064e140c7f78c168a8b137c6044327801a0b941738c09001a003c17282e7185a19045aa8fef163e28844c742e7864e0b9c3168dba85cf0c9c1728fef001a151428182e701f62e12173c2e70a8a0b9400683271fde190c2818a211802137c32b87930eee0b94006833d06b636ec197864d045a290c60a4545864e03ec006832714423fbc17382e50c4219842e1854513be2dea310c4df1479170e3308b090bb22e146918b46864f0b9c172800d1fde288419382d7059e18cc2e18ce117d6336428183cf0c8625ec4bc8c011276137c1de8cb48b87198431086c30b862dea310cad70c422d02193c677001a288419345c385a21dbc6914327801a0b942e18fef05ce19843ca8b0915be2c0c28183268f2b170c173800d05ca3fbc4828cd90a06190c1688bbb1802137c15c8c9f1dba04343ca490585ce003417286610e4328f4361c6370d85188626f898a8b870b9c172800d0b522a622d0c4df16810b9e00682e5001e2c645ab863b0bb2198419e82e7004204ac09f8c191846261a22ac9e909910b9e00682e5001e302c1738633001a0b940078b1916ae17643308fef18460b3c51c810d098e136c31d87a11e5a30642878f8303ae04ac0d2893085cf0b94007800d16323fbc6118c1916ae0cf4330863b0bb21e8479689050c42302a172c00f05ca18cc16e82df05ae0b9c22a8b51184e2c445c881ef132e264c4b484db0b42131c262897117b511562cd800f05ce0b945a985410cc20b5c7f78c1308aa301a173c2e50c66003c39082e709b6131c262811314b22f441dc880b101e24ea173c72105ca0b5c51882e71476170c2818b8918e62c2a2e1c2e50e4228c41738a3b05ae0b3c0068a210c72251438382e303de2d742e142e794621c840078b1d05ca279c3198a4f17e2307428182e6949f0b9451dc633119128c639082e515b2178c0078b5905ae2c943198639119228c45a485031ef11dbe26d876f098d25c608983b9005d1c862cd800f160e15042ea866105ca0b5c31c872115ca2c143228fef12e22c32390c00f160e15042ea866105ca0b3c319863903de058c34a850314750b961728721149d2b8e33085051b711dbe0868a388e43166c390445589621152390c2e5001e3fbc60987210a82198460384b10cee1152390c76f05ca1c82560c3bd09911dbe172800f16a518866b78f828b87348c57145458c82170c0958fda895f1dbc0cf42e58b360b92173c63903de1a543b58f2705d20b8c086862316661322172c6771582003c58382e502560b9a172c5030cc613b44f386390a8a0b940f78b05096212ba2a2c9e70c4215042a28c0c85cb140c33184ed13ce18e434a8c9705c90b9e0078ac1160e140c33189e70c720cf419a822d05ce150459181ef15ca2ce458242e793ce2c741738b9a96472c1c2818663001e15044f386390d2a1e8479387630b6e2c8c62a8ae4964718e433686fd0c0e0992583c00f13f92b060078a3b9fde29224f3c5e30baa2c724efcd231681262e31b86610bb23de45918cf716f5261e7788f83181524c619e817c920b2f1c2ec8661068e3bf415a8acc8f4b18e43d347958f2a351a390c5a3152d184e32186128a8b) (ReplayFast.packedGroup 6 0x19041c187ff1c0e1e4c3c8879903821f843ed87010e961da40d489571ee2264c0d5803f021e1afc36286c70d4a01b465e86091939031e2a88aae80df0bac189405b8bba11da01ecebb09a23aca001c6470006037c40940038006169440940398c562322019c06700c63ac426a8ddc800700f43f080c90752250431e83a90072195c3c9870f0c5613f40958003034e016c037803306922662037c03d019218ac00183a9034e016c1758653018e031418887bf11920db43ed83490409016e32787d4800718ac06483a9007218f432b87930daa1c3c130803d000500ce41a88c911ed000e1d4863d0cae1e6c39583790576000c28888648007195c3cd872b06f20af415d83750526065c3c987010016015c059871b00063dd464f82d106ad000e02b81970d661a7c35d869701661b2c032806300c201bc0018005007e00cc62a805b040e3222037c19700ce0194031806100de3aac6428cb719620bb407c8f0684c31b642c6403981920ea431e862b00ae1ed432788a71dba1e4c3cc879b0daa1c3c3b4872b116e144c2878511117609841a783491156232440e81a70a1614b448a80e30d6a1aac5e1812b1fba1cbc01c82ef0892037404e42ef892a22ca130c261119222ac27e82d51169098679a881c840b019c0318dd909aa3a920e6c5090e6d06a63cd872b0f321da40d4852b01c60de20d5c0f909661362064c7ef007a194c326864f06221f4431b806700ca018c6278ddf1d6639c426988070faa15d430940718e1e266201ec63d131a0ea442a864d0c9e037c32b87930e1e1a2c3d9862b0f6e00f427d84fd10da108409588c70d060d1c4cc890311ae0ffc48485eb0bce221463988fc807b18f432786570f261d3c05b8011007a0cfc1a080a700e2237447088d7104604b47c14071801618f432b87990ed20324293852501c2031400e814d0f221d2c1b782d112d2327c01f8071068e06240d58839106a12c426c82ed11f506ae032806302a2056444b40c98a06142c41c407185a218f4326864f0cae1e443848c9f12d2002c062801d029a1e643b4879306de018443486630a06149466380e100e219ec6bd8d0b1c3205541308626807b18f4326864f0cae1e643b487910e121e4c31b836f007a0d1c33d80c90a4a149c070886900e2198c3a7870f0c7a18a446e88d709622edc1698f9f0f1610842d9822d0b9e23aa038c00b0cc61d2c384874f0e1e1c0431b805705a20bbc178807112ce240c2588bb71f063dd47b88f9f09ae07341cf847b007e0a5c0c94071840a15dc0c3874f0e0201c434f86a50d8e1b940d588ad02a23e0c271457780ce018468c85771a4921a6470897d05a221a417740c98c7a019c28188e112fa0b4474682ee807b1a2c32686830192140c2848675007a250a064c0c90d1618f432b87990ed2149c0d290890729032634586830c9a032478a48fb80ca018466d8e0900da05447c440c98192031c2f5860281bf19341d484df01be259a3dbc68b0c9a0ce41ad86930d0603240638ffd0b7e180a3d9c855075223ec4c6458d8f660b2446487b681bf002c496862b019202dc033806109b63cec06f800b125a0f1c2c6896291f723ec26f87ee91f7193431588fb0022007408a800b100e1f9426483c70b1a20024a0cb050fdd23ee345863d0c9a195c3c9870f06822c0c3bb8b0512ba140c47d88f713ca0d6c349886d0d0608b42df85f5007a25ac774894091f718f433288fb198d2c1628787f49607193431588c909f613f433a812b118e1a0c1a387db13330b4c18e48c78192031c2de860290d308144344855931a1934463859910a92636323881290db031400e8ffd0cea0d040a243a990da0ea42d4899893130cec7fb43a9931a26242a4806700ca0ea24c4c59f13112b962748e96931b165c4c64ad98bde046c2b44ad7955e091c64d4aaf8bd6401a358c18f0d61265e3458996953302947e441758baa05d2549c5d5162d11a634884688f0f17c43c348818b922202544c5ed1eed06b619d81ac8ee317a43b846ad8a121ab238cc6870e31245e2f7891680b7016c7a942c18c72323215fc2c1057e0342527c5050d2928f6344853a8e33191c33e82b10e3128ee02280769463139429c4a2d8c9a180433f4a179f9a1a0a4f4c1b913bd279e21884fa93bf0d841af80d08fb31a241af867f054a1f624cbc3391459264e0d3850b0a4d263e2e985dd17fd11ce042808b08e5262e043808b0a01261e2a683c10ac525ee3f685050ff125e61a081b7030525c63288586827724ec09d4931896a12e40a6413b827600ba48bc54f03e21592482c1990299237e2848a9284cb08d413248db846a0fd446d85b69117142444947ad8a06360a3cac3c1096e13223b7c08701120cd22c7c08b0b1d0d9e05a80c1058504f609e836684a30a84128473b85420a942e54725846a0c6a378c1a10299170e0148fce8b1f0e9401744e381f20472270c2a904a5127e1828fc5060111c6156820e88df04e427e413b822204ec39d42d98ca20b6431a444b8bca09aa10bc217198a37ac71e440b889613821fac1e71ee10b6e1fa840b19f90b6616c82da8833013c3d64217842e106216dc2db005d088e09e8500842f088c10b8cce88d73b6c0178111098d11560528470885f18ec37844199cce37ac67541038206041431a4407861a19721d4c6490b0d0b961728e670442))))) (q (q (q (ReplayFast.packedGroup 6 0x153c0f88a8885db19842e98cc6857b142c39b42ab94a2125451b42a7836e14e2150c9fd03de295214ac2d3052708d4190428f8aa217e42e5424384863c5a13ec5f90b01098602580ae84bb17b41e6856284a317bc7a3424d8bf21142124c6871e8108fe1e684c4847b17e463442198c9a17e42c140059cf239f473480051abd061e339817e81f303e40c387ae83af014c262418b896223620a8c1d703160542103c5ed0ad50766080810509f9075e0ac815083930aac12941c38d16277c34041af8a6e03cc29c41a9835239dc2b78e7e835315cc2b88eca8337066c69541539a5a366c0a98da48337368c0a98d9882a335240a88d3a831705546f74189830a05760ae8acd0b162b420c2c5a90b36164c564415d8b3e165c615414784ba034208ec0bb094d040e0818114806b1a440d2815d006903de1a0817e80db0684195814880d713c468240499a3213c46894035806a02344bc8049034a1a444e1853909ca26ec2d689b48093069434881c8806b01240d4806d07d206141f1803502a6056428e81d702b2041c035818b030e3642035c15900620fa41f180d706de06bc37186a300d60ff41148db306f636c2024c1a900da0fa40c283e301ae012401a814f02a605641b7851d18f231b408381a118d6061c640848109aa06bc37186df0d92070c08e851701ee13b40a341858d2206940ae411983c23c8a01ac1a50d2205740d481a502320e3c07a869107260cfc03683e902b2054c06b8049011a01f41b7851d07c600d46368d291b3201640c481af0dbe367424086b3051e0b1a01ac1a50d2214e40d28107035201b41f483e302b20464348839306720cfc1c7814f06de12fc0cd81d9006a05140a584fb08ba081201ac3e901ae01f428e8015005603dc1ea845d029206140d786e30dbe1b246d9805f006a081c35982991b59081e1eb847b090204746f340359b6e00d46c641d9829e06a403683e9034a04641c7869107260ce41e681d9040a05220ecc0f50906129a0cdc0f5054209441268029028a052c06684fb086e129a08cc049029e01b41f481a9034a1a4429c84bf09860f8c0ec820707020e240cd8467019e033424184fb0292051c01480150056046408483d5065e17bc12742078d22069429c851d01ae01240d4806d09860fa41f1815906de08640c4820718f236c40188229035e3dac035420781ae01f41fe8c8118e212041498206843331d41fe8db4840f017c0c486b30dbe06ba0ecc15302b231b40ebc3fd1b31066e1c0867508ce3eca036c691034a01b40aec4c30a7101b60ac815d0d22076426384db09ca139c0eb8ffd104e01b41e68a2b0336177c2ed8af283371dec4f6406d82b208640cd8207173a01b45974207812e2b9c0368ad283af06a40ec84c709ca119c0eb82070bde166c51242199792025c5784207943a025c4f042058172033425341d9834a1a4425f853883af06943488a2b0393139c29c41ab890636120d4c1a50d2214ea0cdcaf7012e2f320ccc09713d5043e00a810e823300ac00a85e90bce0f5203bc2d5063901260d28691009201dc077853d09ca01e208bc08100fe34e2087c02b07a901de0d286910092104403b84130a79038e02381fb03ea17bc2b140e183b20a9c10640df88fa011c05d807281932d840cd817c818b12241d583e6813f114c13540118bce004204ec4370a0101c6157821280d301a458085a9151901a65488a8d0b2e167c57e8afb1e820f1c337865e80cf142c0eb40658bd24092031cedb0989018602a858e80af118480b403f948e0dd201ec06905c900de2e985dd157500ce0cc808701e63d62004c1990289001e1cf847b00be020c0c686bd0d6a1cfc37786ab08523e04096809e800b16c414a847f089a002412c8007000a10ac11e86f30e79002622682590b620a54071847f0012027435486ed0e5a08fc096842c803b0224042828310a500462a585ca801701c439140038fde004474b83a9006e007400183a9001600dc00882eb00ce0c44019803c80070ea40058037003a204c3e8863b0022019400180c906b601bc73782ed1d4d00de26f8812803b004400582eb00c60c4c6ee401184fa136c005864505d6234427587d110260b441c187930e02004418887e118aa00741d48c9f021a0e0c3c8874b0f261d3c380806500c223fc26484b50fea198c2878bb70f1606a475684d71a0a39c423d8575006d00761e3880103d61f12008c4db10260e0c3c9877709d62344005864501be000c08780108007002c08b81190d160ea41c187990ed21e443a587090f261d3c38787010fa20b443d886450006015c58287f50d0236ec331850309622edc1a387db1c7e1494293878b09ae11ec1d088bf1f3e01b40e480e1052e00fc7a74011896a1a2c3e88003003a004406284c90fb604541ad83391ffa092409f867f0ba210842de83330bea202c11685b881bf1a2c26d881300161f4416880de821f0f1c2cd880081bf000c10c869c81931f4440980c90fb501b6320895680170ea4036850f0fa21f543fa8e070fb6002c0648e971025032626f86411506255a005c3a90faa381c3ed806d0a1e1fd400587e50fa209f440986410192031428483c30fd1032633283a900161f9440986410d8603141e183c70fd2178440040c589b6255c05bc10d201101b600583a9018a02dc03180610b4a204c3e887d509be) (q (ReplayFast.packedGroup 6 0x14114822100b2030405a808b010a01ec0448025010e0124647891100d60b0c45282351cbe3a247438d631d0a083c1fe847b073e03541a6834b0ada1ada035c0c1016a0b2c1a180b28093001c43f801d136600141148221010a02240128049122201ac1a1906505060a2445485ef1d3d02ce0428089051217bc13e406b818202d404482c3114a08d472f82f71d05001e002887f044e08a411080c1016a004c0448025010e001c488805d00d6323c09082c303ea38ec17b8e4c80d7001443f80071222017401ec0c3018202fc00d80b5028e0c3c165803c80bb0d6c02e4007909e21fc00e89b3000a089c114822101820094003820f041a194413e839700d6036c0e388a50bb2099437b8f270165071e2f7882681b724a446a8f710dfe1c04386872301b6071c4cc8347075d071e18c837281b741dc3d5406b909e21fc035899c81673dc446a406b8a1600744d98f690ba617d433285ab127e1e2443c869b142a256a00ec2f10b3e26a2003c84f003a01ac0038085004602240438dff1ab238e40aa86e91b4d01ae04580850046021c7218d611c0a05543748daa803b021401180871abe380c72081550dd236a2003c005010a021c1fe800720ee34da003c23501aa00c41c08784800b02cc06d8007003a08c432584ad00d6024406180c105e2180c00281578bda071a002c0250182083c06180b50952001443b89231322254c15d849519e90016002815719b9071e2ae81a9878a11ca0cdc2d70edd0016044819b011606a404280870ae215bc0028e028337066c2b8856f1cc5066e74885731cc9055e2b98d1a81b702cc06d8006826b0d0c6fb41218112021c16b8f1681b7030405a82cb012208c2059c007003a030405a80870a9225c410080b305660b1c16585ef01222f7c83d887f11aa24440f1822b0dd63dc2059c06b05e2022402480b301b626cc43f8911114a0adc11a8cde81b7004c0128dfb1d2e0bd40fa8925097e05e2059c0490ca215241788085011217bc14182890ac63c540f18671068602cc6fd865b05ea12fc49240b3810a021c4d9887f12222354494884f0cc2174c31d82bb18ba329c0ab8892800f001c82d80b302620d6c06d40b3a0ca001e0358006812737cc0cd4007803a001c059812106b6024a090c085011217bc0e34093802600940fa809316862292059c0c1017e04c41b64093810a022412f809318ae095c62e409384b2096c6614007803a0bc4045808500f6022404381cb00d60c1c3de88f1136624a414b812120d2244413783491956338c6308d0919da324411b82350472036423d839f031a03f400380b31e9e109c36880930269048617880c10112021c19981210ce608ea14bc01d05e226cc330892911e203040448025010e26bc10a829706ae244419b833301b6235431986310ce60cf4452898b0aca213c2ec898503c6141c5f0435784de0d242b98cd0860f007406080250c8e0c1c2a48c82860f145417880c30182180a14bcc330ae630c20cac50b032909be044808719ca0d5c656423b88fa41ea0e5c0850112017404785ef067e0a2200ec06b0039071e19d82888323030405f808f06d904a631683f8824316140448087066e100c64a406b816a004c03940498112021c024401d8112021c090801d00930d8c647401d824200740248129071215cc17580c1010a004c0448025010e37ec10781fb197e332c6518c59038e096c0358cd10d620c1c11d406b85f201ac64441298182004c0448025010e26844d789070122248c107887703f6232c0f58f711942330465f87010632087c7c34121803a012409085731011048601180bf0182009410a812102523222090c0c1004a0854035ccdb010e328c0c6808b19ae0e7c23d802700261354278851b0eba1d6c398873907b610a41f483ef08920f54669405d8112021c035401d80ba007413e40db8112021c38e401d8112021c6fd801d06160a04035c339066500766fd826f018202d404280130112009404381fb05960a0c1868c8f003a330466f8883044a214a02ec05d011633fc0438ca91bf63f0c035898480bb012413e805d06160d6c140405d8112017406d8087194a0c342b682eb05f2322c07e812119d1036e343826f018202d4009802505960c344d181fb003b02140448283003a167c4d2889b046a240200ec87b003a08d442d405d9d2e030401280db1ea202240458ce7010e32bc2b680c1016a01ec66b82970396347c0c8848100ba087c7c78cf281b7022c0428c67017e036c65c8d1d06fa3d9a13ed06b1351097e62d8cc104be337a137c64d0aa209f2024c37b04de01221abc3191a0d01260438cad01160122137cdfb010a030405a801301120094137809103f633241ab82cb05050d5e0428c650112339412d836710a60894678426f8c9215b40608089004a021c10685870c620d5c137828086af0304012820d19aa004c1ab808919ca086c1c986e71ebd0e4e0448ce50396021c656808518ca030405f825b0b1208ec18b909686f70dec2c5859710e50e264d4859110fd0e062139074809313fc024898486f721dc0608013004a083c66a821b06af07ec664434f8bda0f42170c02d00560b8208dc3cd02362a22190c3bd08663f2218ec54b0056091c16f8aaf1f563c5c2458143087d0bc6044808b1f5506b62f783d30f0502a6123833b035a0a2c07480a885df) (ReplayFast.packedGroup 6 0x14c80c42ad8a7a19bc236429d809e0e9423183d48133120c04c429b8c560f7a14bcfaf1d5d084e156821284df149438584f28117069c045426384de098c5ac40138a12004a137cae504dd0a2600685f11a5d0a1e2108ffe850313a479e427d8a0e04b427a426f84de2cda13dd019017e3ffa137c5ab1539098e2d48a9c84bf121c0a8425b812e1434772826a84b3193c24f401b9516006c5a1859f15e6096434786490cb6130c0bc401b84b6192c3438dfb0122196c5458821058a006c17a84c10c69096e318862f1516167c579892504b3165c57a413186060c141568130842b0ab410a4257884e0b9c2da42498bd234ba090c5e7024108ee26f8382804f140c26e8026847319342ff867c846f0f141034233871a3c42118c0bb1f6908be3488ffc845719343404229850e1a02113c17f009605f2112c051009a06020eec23503b9088619d8247063a0a144b6421d80962ed210dc5cd0516122c6c44135873604d203cc04700f108662f5824706760a2a106c02b00320452104c691068225420f2c64b020e0c0a0c5c5050bae109c0f2818a8403098c7d082e283bb174c52141cb8bde15a20e0c62b1e8506f63818d3083571c1c2ef866c8353131c20784c8833717ac12385cc832700bc2ab824b031b10dc7dc417b8be211520a9c6310c520c020a8c2b12089051e1a08394826b0d5414e413183ba083a090c54b0ad1030e07a80c281fb154410c40db8b8a09fa06ac67b0b8e18d2061c2a51edd03060f08252817f11740d5409b8cc2026a059c1511a4d026e33186651741023e24683e68117142c1044085810a317410f8c58810b08841148d5a80d327544e581a7136901760848144803701a400d805d00d2006c661406b81de28ea034c225044e086c666405d843e32fa02cc5d715c5012633086c2807b142413d4013892a14b2002c00500260302011c5ed00b1004e01e80050b4e164c034808f00d63f0c024805d1f8601ac17886370046004c08a87f90cc61e8440787e710123cb443c80930fe61fb4212818a80d70214043809b00d602cc283850b0116087204dc085010e061c7e18059013602d44958505125d02d61e3901b119d02ce04280230026021c08a806b0a0e142c0a9808b9f8625dc272892e80d720bc4238879106614147e1883c80d300142d385a90b3600f40358873010a008c00980871f8601a408a818700b225ea035c0050b4e166c01180131f86012408a880500d3136c61e87e680bb17446f88059879a11ca024c0050b5200f4042808702f604d46fb810d067a02cc02c85df1b2e0bc4024405994720b4c42d403d807a00142cd85a90b4e21cc42f85ed035100f600280c100ba3f0c0d28005017e02d406181bb007a0434454833d068602cc034859b0b4e01ac02c891f0126244a035c10d0092024c44640598572022a01ec0c31f86069406d805901fa0484282866300d6001431b8df101aa00f2090c4ef000901ae07e86630a0a109c01ec0050b36164c6f889a5134201ac01e82b9009103f6002859b129d036e0028fc301b604c409082f1000a109c07e41318262001206dcfc3000a036c098c5a910d5036e00280db024316a443140db8cc60bc406180050a0a036c07ec5a910f5036e2eb8005034a16a406d806b10b9036e00286370c0e1e2451c87750f7503563c48a3900d61dd431186070b69030e02e81b7011e004c0118115000a024c2d387e68127139461e408f918a001202ec005118a02fc05a81c1011e030c7e1805d016606f41a0809b010a02242f7828b03c600142d48df10125030e00280c18b52216202ec0bf016a01740e0408f817e02d40e0805d017e02d40e087ff011d02ce331866511f1026e04d894b0a06251a04dc5050a1225da049c6371126216a045c97b00d718dc690406986a214bc0344059800a166c48f4049800a166c44d4005800a205a013c50f0f3d001600280c3004e0f9c0618027000a0924788403d8bd608ba018c63911c500962ef829a803b142c3d4400787fa026a002c005018202d4003801d0062009416588e4804b1f24024801d016a0304161822704520164045808500f6004c0448025010e07d401e8e4d1ca637e47288d531c8a083c17d82f708f60e7c1fe80d50ada373472783dd031a0a6434c40318f92089c11480490c96007406080b50026022401280870ce21974018806b058607d401e8df91c8a0bdc18c8e4e80d7192c3388343017e02d40dd87c30026008c08a865b010a021c04983fd09d21f9a018c673006204843ef4031844e08a402c80c1016a022c042807b002602240128087058607d401e8df91ca2354c7228e53041e0bec17b847b073e0354018822f1b9a323c727890d031a03f4444829904663d3a024cdfb003a0c3201ec0c1016a004c01282c303ea006a00ec09100ba04c200dc2210452089c71d40078186030405f801b016a0224043887f003a001c01e875906820124488800d03363c5c0a3812904610126003803d0eb2267443f801d13661984002822701820094024820f0ba6167c2d589a9127e21e446a895b0c76222a024c00510fe088400e89b3007a012443f82310ca2167c6e589a880930c5c02c80c3018202fc00d80b5011602140448087028e41a41408e6d1aba38047358e611b9e0354018847b073e08e411b8192807b001443f803d1252001c43f801d1366))) (q (ReplayFast.packedGroup 6 0x83e4c380050ac618bc31484ec82a7153c10781528a2327040d38a4c89eb0f3480d823e883b193c1b58680808f011c20e43d597ea30a21dcc3b907a907362f081cc89e7005405544d18cca1342278c227015603da1f4cf1d001a0fa21c0c4b50c690b661c082d889df0f2420f80450995010e021841a83af075c26344ed858e132200ec3470039135e2cd84d684b7179412d41ed8a0e07b21ffc5dd07fd10e627d89e708d210e421d8aac8613041c184440f86c6103a271c20b12e10f3e1e78111005d00f62ee803c89b3137c55f44d78b52275a269c6c3157d13463308ba4891b0cec56b447b891a11ec53d416185660d1c0a3403582c200d40b244bf814a05fa0a3c691036e051a033c50f00cd12ce48e81a1126d127e3a684f6893708d4549425f91ea193412f42c383b20b0a246c5070a1a2f2a240c20d155911ee2828a78860b142c0d38637060a0654395860f06f10716341819d038911de05e80cd037511ce239868083230d740c8842a8307060c0c044739ffe1bc2235c14d01ed119e53e840888c728942cf89cc88c3191c25640df86d2037a22ac64704be31a21fcce8b18de0fe2145c5f90d7107461a1828a8193041c0644003800607421c2c003070901ce001807284bf000c12f42c780060b1a228c00311cd018600180608187000c06141518006054216cc00305b1113600188e880c7000c03142bf80060afa215c00313bd103600189e88067000c019413b800604ea1eac00308d5003e001800e8777000c49d434f80060d3a1d2c00308190e8600183ba8547000c151439380063f420d8c0030361034600180d08723000c24d402f800600ba1c0c0031db509268078249003d03ee27e80fb09fd0dce43a903286af052427f43338006033410288e6865b17c478a42df86e608b415983ca85bb17d40ba41c38006193419b81c2855317c449c41c984a60724154867e851717c4052828a832f17d4018419386760cca069c3d318761322057c0af0722012c264406d8e763e2a02fc437031a01b427f40538c5e18a427d85c52065006e215845100be12d400d84c900a6118402780d30287191c25a8c69123a24dc7ff85c5075618d2069c33d1fd9017e228801b1e7213ac215845100a6113464c84b5003613241e98461009e086434489a3062227840c98c4280a711840018451096a006c2648f391f861134215866300a6050c2f3854b0f2a24ec31a8f490c9e191c275851d0d1213f47d38fff0282041c192832308760c440088c451896312461c8c4f0bfa020414c805f032e115424080d101a61d7a0a1c42b08a212d47e1801b0992050c1d28ffe832727b40f78a248287000c1ea809d0286064a029c0030c9a15442fc863505ba0b7c49d858f07420cb42804013834e004a00dc45106ae0e6c086844d0856014c261838108c60144025846102421dc410c801b0cd2199c1c9446388a20e042158b2902290e4e50989bb144a287451189ed012e07bc0d38392870311447f7842a80a711442158fef08a212d4262805308560d5c3238461070214040a182c28703000c25a84c51f860e9421b893b070229f2230c66114510e6e32384e708b90d5e0868451096a113421586690cce1184784839b0d12232427e81411346041c1ab84db0622312c6278c3909aa2f4c3bd8b30873711442158fef09d60e6c22681bf1882114e4dd8453142511867ff845088bb000c7e1825f206511566278fff09aa3c246254453834e288a063c5f9018d1146331845117b216a4555445198d2198c3308bd70bf22f542cb8aaa889b10ac345835b0d060ce434986610cc63ff42df8bd707b30f647ff44498bf2212a216c5eb0ce910ae3328a0488531934115867d068e17d418d86230b6d1096337884a830724140c144118cc63bca001c4111d2e000c273841188221f121ccc69106820e6220ac313071d104e2f585ca882316a4409440f867a421a205c5ef1df1100e2f58ef887ff198c52743f9868602942f8828c87df014c51f43338bd6091c4bf83330c6219d433c8aae87d312d476f41778bda0f340bb4385810e1d221b8c3710b360e121b8c371070a167c55843e3919a0db2023c04700f10f7e03e80831a850f6e040807d010635a20fdc4e50995074676d84c881bf1a245164073897a12ec0174047808e01cc05d904f07b6074406f857b01c5037e1ef80df008e01cc05d904f03a20e5c0fd43df808e01cc05d904f07b607442be80e287bb2a3c15c8aa887b7011c0e883c703f5097e34483af0a72097c29b43d78336122c55743d1817202ec0e28682877b0cec12386ae87570684194805c87530d6c19c832e8743155421e85ce873f18bc2e085008737102c51543938c7630bc0b343898bba1e821c1c64f075d002e095800a86eb0d0c4e1400b80160dd21c0c54b0c690dee245843e86cf067411441ed825a07b47ba4357835e06ec29c43559c1637b46ff8dc30d4e32921a8c5db0ba6294a0d6c343035a040a1a6c8ed09f50d2e09584fc8317143c248818a84bf03cc12f428984920a22132c5d904c9007e2ac801e854f1a4415340578906015a19bc689047101ae20a806a8633179c7db411780fa045a183c63b0c350c1631b89448607142c68b43018bc214a217dc63b0ed90bd62f1853285cf142444e402186720082165c69112c90a460738290858f014479b42c3822a) (q (ReplayFast.packedGroup 6 0x97c26d8f3d163d022e0458a20826701240998a528117182c196808a846f02cc107859b002616a41ce8acb158619842694043878e21e42f6868d008611d2002c20f000a08dc24e82110b2616a412c4237800a083c05985930b52166c009823714d221e45a7850b14dd08de059821f04a214e412c421f878e02cc43c817905b6078c4b484db20320b42009c30514d500161078013042204c4002820f0026127457f82110166164c2d48237023f0f1c04dcaa3159e011e33081528027004c0988013000a083c059804709b619542c9809b078e14e480c811f0cc6198460d411f8a5618dc0a987a714ee2e3c5b98ae117322e1c3a383aa8137164c295859b041e02cc3298637074e2e5460f8a85162a198412f85470f4e2fe4086874706063ce41ea40698bda13d2023c013000a083c05985930b5214ac02383c700d2054c55140698cc619845cc80691835011e2cd859301660e9c0998b948027083c0098879008e026c2cd82d88137011c13186610166083c0098a1f000a21e45108cc6808f0014107801310f22884059804709b63cf42cd8049163e097a023c20f002621e42cd80470cc2294a023c20f002621e4002859b144202cc69180488027004c3c780130166087a009c005041e02cc00985a90b36011c53084df14b9011e26d8aff0c9a18dc08f83c7012a05e47a190190ce6078c023863309960f8408684a905d202e438383e9013619b208fcaa1023e19841fe411f89b62bfc24786370f4e151c3a3810d1e72047c1ca83fd8a8a30821cac3fd17de0e5460743fd89be2f9c60083ab884e0c0a08fcf33161d004e0028aff041e0eac2cd800515fe1934059863700261a2c6dd84d11a461e8456f8b9716b61c343b1811e87570f1c2ae8178872b025c213884485a30b4452d850514bd0b4628685071565054e31b866d1a460b4438384db02a60b8a182c30514da142c5a64305872a0f0c182901f1e7a04343c683ab1b290c1626d8304872b2e342858a7484bf348c26d83fd0a8d07d6531850d156d016650b8394800b083c002825f03e9001610781f500b2194c0028189053712840e141f580b241bc2cd85a9053607d4196805883eb166c535839d00b202cc0fa8fd3009107d62cd866109a207d41d34049971a2e5c0248b7a87fb043480f4397890e0f8a02cc20f00b208dc12fc5ef016908de107818504231394002825e80b3083c05980590be2084443c823702ee13d409882510a6508461078059091e02cc2cd808b0422136c6ca8f3d072e0eae2858507181d0e5e02c859b041e02cc247808b0422136c79e8b1f203e04342d4863709b21a545a68733171908461e18211060b292c281850b150229b40348a74842308445a68b8d02663082108c21114fe012454342118422087e1318a1f05d908461e186370ef604348048a19163e0652045c59b0c1a174c6108bc5150e302426f808a80d34024086878c80b3194c10780b30a36016448b812f0422149418881bf00d23efc7138e2f043e149a02cc39d016616a42cd801309b629ac24786371b2a13645a68c03171a2fbc61082d10cc228e43d3810d0e8e3ce460784b1084e0e5c02c40138b360e7405980130c2e0c12009c59b14d60e7466386570cc21e646108bc5150e2fdc3b48012872f055422b43058c862e345b3830514e9010e062804284a318fc128438b8a1228ca1aec50914690b6e16d850b0a1a2dc21a6c1b30a750b6e538850914e50b662d08b4c85371364561425994ca143455c42518c82190c5be4207879a081a119c6290699083e2d481a284170eac1d741f58c9a36ea08fc2350851001e003811e824b0b6c68083fd1d5d03fe2f68fa68167135c32780b30bce0c641e382d88167135c3298233078e02cc2f780950ac618bc07f835d071503fe31784c901fe0c5434589948167135c11983c70ca60e5c05981f506ba0da41b5904f0c9e170c7a38315024a0a6c27641f58a220e5c2e183c7041d02ce32984d704660e5c0f183c70c9e21e404a8aff0ce6170c23d825106ba0dac1b18633096a0c54498825904163db40fa8c3d0126013411284db037e02cc4de89bf136e140c183447b8a2202521cbc3c702f2153c2b3835d0c5e0e2e18a80ff099108ce32784d7046617bc16cc515071508ce26b864f05b20e2c28a85610b8609442a48f471aaa3db425a867304aa34d410581f5009a060c12e82330b4e11ea119c4d70c9e0e2c28a867305b215842a48f471aaa3db4265865309d60cdc2e182510c6608cc1cb85f504aa34d426d825d15fe078c2aa45158a9200144c385150ac50b6626b82d907150d36317834d2065023e047867c8ad70efc4614047808e372a2aec1e3060d144632785108aab18dc18382630d9a331c30c864120c22c9c11a8ad48a9f193c2b585118cde1a021d1c5491b960e8c6aa406980d2166428841318b5204c2292c5a90a49144e1e0851284a315240bc856304a213b20a9c1e302a514e62f6823702ee13d4299c1e30f9d081e2f68177040e0444107452f8d223bda295c5d30bbe2c6a294c5d30bba2fea0d1c5a71399054e2b3862f098904c62c98a9a81ff18a4318862f026203fc09280cb0346054a293c59313b114962c98aa68a3702ec06784a88717169c1c545178b52274216cc5490ca200140bc83d30782359c16c44ed800a13b228acd550416144e2a483d305b1) (ReplayFast.packedGroup 6 0xd041a940a991423dd2027c5ef0a960a14123812101520634027447d8a9219246aa847d019e0abc788885088031a1c205430986720c221fbc5d911b50ad615a81f887eb1a1c77c430985ae100418443d7829a0f5a1eac2b703f3079c1328fa107e9037e19b821101be03420eac31315620f541fb410983e607c401740618c6a0754084806080ab01541e381f8879f25fc318819a85df12d416882ef079d14563488fa487e718ec1f9416383de0b4c2a0812b12620a540b187108a2327ac11a8a108a0302ec05c836c871b0ca481c408f871a023a15dc00909f90ab615d82ac89eb033c7c944f387622ab2278c3b1087d0fde6b98c5f07ee35da1f8c3f11ca90a8615089ea86a30d446344471a0b211c419743e58d0e3bea1d6c0c507ca0eb427d44ef86d228f2276c5e70a5d019e33180668743170c1d044df896a32646a544d9850e016a0e6c63903990ee61e1902b1532123c1dc40c98e6a0322099c2d706b204cc5ef41fd841a07f2269c3b108890fbe08983ef099110c621883568667044c1994435886a2a621dcc4210f590d8e16b836313110da6108864f06d1018e1dc8062887309140e844278c5610e220fc2c7029b00b43dc40fd883e109c0a640e1851e038407e44d1893a13320f4c1e904d112a6119849f816a0e0224ac1ef18690d36348834c81b7122c06d447b8bba363a23ac507093d0f4634483d085870b0c79c430386062ab2239c3fd09ad11ae2458ffe88a3180c340848b10e911365e188cc889702344bc428d8eb210e414643d783360f5c21f42718d2234bc1ac827110dd0fc666283f11cad10ae15b826a88530b841d843318d1219f47e5853a86130b5c184833084bf18bc12f84c8884f13cc023441f836e0d04278425585ae0ce41ac886f04aa041a023c1b7008e11aa102c20502890136315804c8277092c09d41cb8396097c56c441d878e05e220dc5ef0a5d054e3458ef681530cec1238152809f02a40278218882f14345f14401a0b2278a1fec3ed00090f762bc80070836118a1d9c3b307b90fa62f6879686d3003c1b483ae87c329242138a3687bf121c341427184e2051a1d3c3a713b90f565338abd012e2a3a1d9c2bb07650b562fe85fb01a10a4e16a8292839307840e443c98d160d7c51643b3856e2bb21d5c12d096204c2001cfe100050e9e4ea84df13a1019e0d38066873b0d840a243958a1e10421c5c31900090e0e331866514150d9e2e986ce86bb0acc4d643518e32180a1a7c12508c50d2e245867c83ff1ae40ff867e86670f248044107820e0cc2185c38304220bb41b48fd706ad0c1e24a819480bf014c490805f04b10c164e1850b14a10a3623780d084ef09dc22f84fa804b009450d4183851a270a055c183015602e40a642ff827e12ec21e8500851b29440d38a1a81830a0c14685eb01810a6e04b844a80b310ac02c4107820e0bfa14bc2970ae215cc75a42979cd615bc739426d84ee003c2f9420384da146208dc2970236080c680411b88020fac67d40a78c9a0cdc14d9067081a14f2001c0030235013625c84728007008c1e685ed0f2a1e5c026800305de029c05e80eb088e1a32181c02b02890bb6327903281373ce404d900885b714fc43042d983c609a2168c11b079a0bbc0f98002857b0d2c39742578cc2095a156c2b715d109f62f78fa684df0f34815425f8226044422642598c560eba118c2310725095e2ec82bc84a30cf407f424181960cca024cfc3009106461ad819081b718bc06d4237841e0d3a05ac62d0169087e3488f2a8437198413142118d121072107c54d0ad5082e03f83de83fb12dc56041f58a0609ba0f2c66504f90706330906082a7086c2e5413386160792013c663004d04c62eb825681b70ecc06d40a98bd602a208fc66503f9040e2f28302816f408c49b40b58c66082c27e409b878613aa045c367075d011e0db8979020203da002c0050b5200de05989c88027142418340058b360014330801314a5001604580130b36083c0028037008e0f0c52589f70a061e3405b8a44808f0e2c52540378c42292a002c0130b3600140458643006e195c66382ed0f32182c1ce8a210d8230843b4852d068602943b3878c806f022c009820f0f1e00dc1a8825e806f004c045859b073a1c8452540138b52164c10780370116004c1e3817903c6026c3308669008e098a04dc20f00260f1c43c85930b5200dc045809b09b61e3c80c8153145e2ad204dc20f0b2616a401b808b00260f1c0bc81e310f225a47e988df152d004e10785930b5200dc04580b3158a004c09883c7040e0d7404d40378ba62b3c43c80368117083c10885a90a4d012619b868911ea18042284005800a02d409840058026001410786530116040c009820f09ca0014277811f0b52166c02481f4823f13941e1901f1e7a107c20b8bfd0f460ab2081c20f0166194c2c985a9016a06245678aa3078e19842e98152816b166c2d48013041e139400284ef0092275a045c189048202d2024c4e5012615240e081028087193422e40138026098c2e98661041e0014024804314d216a454b86c31529012681380138b52164c002820f01660124009804304b214a408f40498026083c1e385490ace078c43c812f15fe16a410f8047841e0f1c2d480b300922a7c0238ac680930c1c26f8516802702cc107859b046e022c00980490266)))) (q (q (ReplayFast.packedGroup 6 0xc409c803b06be0f643ff8067057e0e641cd8312812f0b842204067884e0e5a02cc68907b200c401e84fb067e11040158145001202e41a681c300b100f631584bd073a1a02018c33f0d1213f427f844d09763b8c2458031088100ee344814707be0afa018c33f085900862d7863b14920c742588394803b07ac4ee400b803a139427481db14a2290426d800b14b200845088fef1492198c281803b00620ee44f585df007a1e9452a403d803a081c018c1db09d200740108a111fde2924331833d0016296401884e514a2290426d8a37055606d43d681270eca108409583cf039a29541e381211f5608947c6402183b613a40058a59003a053c2728a5109b600f421080671492008400340678062007427284e903b6294452084db0962140c3d682ab077227ac2ef84110c76001a01ec1db09d2002c52c803109ca294426d8fff1492140c01d803d146e17740da87650296001a01ec665003a13a40ed83c3153227ac2ef87a7063218e452a403b89d2076c52084b10062139452884db0eaa1da40da8a37078617a40fa400b8062007427284e903b6294452084db0b5e198400584211ffe292418e84b10a060ee41e1800d13d6284401d877d0ec61d543b4822303ea17b452a403b8a0619840ee8a5710f22954111849b05823cb42fa8765084a07d2005c01d09d2076c52084e514a200ec005877d0eaa2edc5248fef0136043401e403b800e18ec330803109ca13a40ed8a5109b6019a005c01d09d2076c2118a570c9a001c2d7803b10f20d1c52a8175121617d44668a1b012e28440058510812f007427284e903b6294452084db1fde007c1dc8a48806300740a781db09d229042728a51102e136c2878a49096a0ccc7f78937027a3ffc003846f142210840108a590ba600c42848a37013610cc086802f007a108c52b864d10f207841638a5503a2058c4f5403d800e1de4508403b8846295c32688790d0a0b7452a403183b613a426d84e514a200740a78a410a1e29240038fef1422008452c85d30cca18ec7ff8421126e04ac32c842f0cda1dd428887170846266452b8347025e193452a81970d090086332863b1ffe108449b812b096a16bc4908a370bba142401e805b0f421e24217866d076a1c343a2870709922664173810d0532035c01d82e8803b076c27484e514a2136c4e183050212295431c8021096a24dc7ff812b0842025c00e8a590bd6248478a8a370556286c0df81a70e3e064c08681a9187d00762ed86390cc200c42fa85f714ae19344668685003a286a04bc0071ffe295431c830513d60a8404b809b086e043452c82e90cc206aa04bc9eb1386001c7ff8421096a176c31c830514a228dc15580af0206025c3a283b50f1201cc24a406788f628da010c1db09d229240ed84e9138613945288a410962143c0848a550bb618e40f28a1109b6019c50d8663060a1e84208879f1e5a108424782ab1f060f0c095846d0ec217a4010410983b613a4272830513862944520881709b60f1c0ab8a490cc612c428780070c7611ec51b81fd02ee043410d85d30bbe29644f5812102123c6408081ed12fe284210dc66308220bbc3cf417783b613a42728a511482143c26d866308f605dc51b4157878e01cc1e384b503b613a4272830502f2048452b8a590ba6055c50884fb0842108c3ba8659000d055e0908a590ba61984804810d060a055c5018547000d055e25a83051386294400382d70a86174c2fb863b02ae2f9411682bd0752286a009c5dd0025076e2d4859b0606275a0d6c3c70631062e2a58fa5035a0b42003c00713ee0ecc4fe8687049616741ae400786a627f4572800713da16544fc400795ca001a03cc68b1c8d01ce25a84fd2012326449a40078c9212b44f687810a92128c6348073076a197c2b385ef00f2001c7a38d5080e727c44fa878113de27b42488c690bfe08f410d8263094619243e9818b13e612cc02e8c5109b101762a4838107a60f041d18d8b126e0eec0ed807300b90ece2d189c680971dc425a9009009602721aecf4113d90d4e3128303878e0e2a0a4c30302910c761f08a58862b1ffc18942178a1a179434a4199946e06644e141d5842e0752187c005061e0a8410b83f115610c260dc81b307920cdc06843078d1600342f38ffc812f179404b850d08b61d0c3a2876b0c3a156a07ec3e301fa0a36315828c83e7152c0cd81f103e60c7421e802e85df123c210868c8097012c080816f022906f631d81bc8513135c16281f707660a8418a8e4c836306c4137d03305620eba082c115020a131211bd063083d088e31c901c841f1a1c14441c18692002a039c073044600ba087c02b021e402421f41578ba60702043c1571d160d0c25f8101010e08dc0ab8e8b068612fc0808087041e04220abc15704de0444177854b0f0e0bc40848439005d0bbe1df843484df055c17882d082f7125c3d6415782ae0d0c2f7853504dd055e19681571b2605ec10782ef088d05ee0bd80f302f62a641e284aa85bf069c39586dd06f20d7442b41938bba0c1a0c0c13f0325002e005810d1eea1bfc380870d0e460b7c7cf400b814a0d0c7458181034a002a149c23505263fe417a424d8bbe34c40f387050df210aa0a5c63b1b4102ae055814a849727dc2c589f8820f0ce4437824b05ae09342388359020e193c184410786b20ce416b8106831b) (q (ReplayFast.packedGroup 6 0xb42029c1a10719013e044813a8093177458940458bae2cea021c5df2015010608382710ced00f623e8f470bde261a01dc33d065d00ce0198b4d007641bc01e8b4f0c9a010c3438407152e010401e8b4f007623042f7907b0cbe07c42894043808600145a9404380862cf42ee8b2b007a2d3c01d85eb008a29a4024800f0cca0a3c116804f16a618dc33687171db202cc590404f807a08f45a74049807a2d3c063803a808b01145a681ad166a16ac54b4045808a166c5a94045807617ac1fa4043952e00f45a785ab0b3e2cd443c8b4c807b165c54b403b952e00f45a985ab007501062cf8b4c807b00f42c98b4e807b00f40198b4c807b00142f3828f07fa0e2c02a83fa80772b9459a40338b3e2a5a018c1ef0a82176416982351ee21eac25787050dfe010437c87750e1a0bd413285b70b763e7c06c8155089e0a7c23f818f1ec100560f9804e80232a9400a85a916862e8a007c00f00222b945d1401581662e8c572800e802316a4552400f973e16ac55240098d12004419b804308920e6c00484e51ffe00f41b840099ffe00443448449045619347e180090092003c1b484f313020bf4094400f8022003c004c01100121524326849e80130764008804311ea00542618fff006202d408a8045096a00241ee40319ffe0054008800f809212d4004c01111ea18043448449045619340048fc309fa0684114800f1192120200ac6890022112447a860104223f0c4d18031001e0cdc07d896f01be03ac021801503b2193425a826d046e0302018ca3d1f8224da00ac0f101ea28f2008c39b0022005451e8033006200247e186890076193c277826f0466180c25a89371ffe402425485bd00c23be42b28288807700ec03880108077005451e80310d1200ec51880b91ffe0264804403b80120c440088015147a00cc7e180c300760e4406880ef05ca012e0d189dc807700440188015147a09bc2fe862b09f602fc26440118d121a0c1768009206618ac27e90310c5231a418884fb018a084c14b8a57000a104c14482ed00121a2434190330c5613f481884fb002a28f40198031002200f2019c483090e0dca018c015064e28f40ec80310066017c01d84e5040a24da01dc4b50066014c01880b50076191c31a403b8d1200ec01984fb0b7a00c400a8a3d00be08747e1814101860ef4004805303b2045406982888077002401980530d1231a417690330d0618ac27e90310022104c14440338062005451e83270d1200ec24c80330c5613f413b804b0d06068419190228097005451e803b093200cc31584fb08be02fc27e8629093a0eb41a883271f860da4018806b03b200243448fcd00b2032c1579023201e045403980d3061d00ee0188015147a00ec8198487006500ee51e862b090213ea019c26f0c0640ca018c015064e28f40048689006218ac323803909f613f4241817104ee19d40198a3100760f44253403b802a28f431584fb09061a2433d811d08a100ce00486890bce10b41444031802a09bc81984b509f613f40b883310b7a3e9a00acfc30d120054018816909fa13fc315834b036100c600a81d900121a240188033011618ac15d40339f861a240a0803b0c5613ec27e804b0a6e06bc01983650d060b5413d404b807618ac27d80c5002a00c41cd87a3001214c418884c309ca01cc08d834f07fa28aa01dc01500121174137903308ee130c254804b0c0500c600a86890422268c05b4015802a0bb43278fc3006211ac0d84031802a1a244d180b50c9e0c2c0298380802b0054018891d031100c600a8031001200ec05d80bd01ce14041cd868900ce40cc315862909f613f4191867500ea2abc2f8848480eb002414440678012180c1de8288807706740048fc300760544158848b06da10240dd403b833a00540188009206618ac31484fb09fa40c403380cf037600ec03a841307960a0c0a6844080eb0024634828880cf40cc0048689038a00e40dd403180123f0c01884f5054500c60788689075e1a0c31582a509f6122c0184015802a3ffa01dc16b0461005600a86890d060024819862b09fa40c4008803b007b362c804403b819e11dc09f81c4802b122c00a8603087a0f9c01880f301da0e6c34481af00120c442728125070d00c67e1838502a2096427e4015891602ec137862b09fa17f40658485001205b407f40099f861a241ec8015006206dc0d9840d061206e41ab80d1123a0ebc34185fd0c5613f47e080090056110426881b7000604d2018c01500620f643448a3d007600f4819844d0d0618ac1b0819109f6051481182cb094200a40a4902f0022043a01ec06700760b2c01e87ff073612a433d841480cf00c400a8191123a00f418a838e80b3017c301403d947a00c4152857e807728f4344803b028e0ebc34182a501ea0a3201dca3d002a00c43ff819101ea0e6401d8c69062500ee7ff80150062064416582330ffe0f6433d8153070216f404b401580621ffc1ec8689019e02f40668015147a120c24c83df090e03f41ab40158d1208e406680bd00621ffc1ec81b708620d5c05684830916122463d834b0d0618ac15d837d06fe00a400a8215099a01d42e1847303a900c61ec8689067e4054018803b007a0cb427d8059019a120c21d848b028a28f43418029002a0a441bf84e1080a0a0a02cc68900763f0c196833f085a016201dcfc308d2) (ReplayFast.packedGroup 6 0x1fc041808f0ae6387202ece930a4603e2029c91d0d0e191c03e8083010235a40ff820b1e46077c6c3823d1aea023c0918d7f058a34cc26a8d71055a219a014c08300fa0204054805d016a02dc6b4820b123a31a438c86f100a600a408580d504a502de63d805d015202dc08b864707ca247402984f0816f02d402e888118d102d6107805d015202d43238c7b088613c412380b70652045a05bc219050a123447683d6816b02a403e8083010235a4105832b12390176054834300fe01f402e813f0302082c0bf820f130235046c98aef1b0a351469f901907d613a4200846280bb0f940548343096a01f404086470d0e12cc21681c907b60174340822907620bcc6b240a9815224dc34380a9014a0d0c03f808301023be4216827908863842057c8f3059222ba056c63b0f3902a6343816b02de02941a18403081619d413c80a9015a0a742649009096e1112056c4a3010602047168e9302be148c4a48493126502a627482790152132c79c8d0e8153020c0408e2d1d2a057c2908f39129214144ba409f89ce01ec22a406f80fa020402140658df2010a02cc06508c201bc42680af1146027c4d88065015a269c2e980a900fe020c03e8081045e234c48782950e261be43a2877500b209a416d85ba815f02a44138064815b02a404f89b100ca02b441388a2815b3fc43bf86fd0baa02b443e40a9813e26c4037884d00ca1a4433988d302be14344ac8ee31f4a228c05489a6815b01f404081e8813f234c037884d013e228c03e8081015e02b419c890f05921c4c37c874505ea269c02c81210bbe0b62057c15f0bd214344ac40ad9e02019204fc13700c901be032809f00de04dc4d8406f91a601bc05789a71fe21dfc38b82c9015902be04f841b00c9027e03788a3013e26c443e88d30bb201f404081e7015e1bd413440af80fe1c3414a80ad86b6243a054c07d01023fc44d582f4813f21f403284ed0b3e269a037c8d300ca051c159807f010601f40408009130625cc258806f121e0b2438987150df21d5427b866b0a0a099c4ac832d114501be03788ef0c9e36ea037c06500de082204cc2c911a501963fe80650132260c041809f176e25ca04fc0650ffa026434589830a06057c46987570e2e0b247fe890e813734c443e409980fe1fdc281815f01321fc47c187570e2e0b2462987dc81333a5c26d808309d222e40bd88b0812f267c16440918a161424418406580fe01f43fe806511a6024448782c90e261c5437c87450db6025c426850b02ca057c086900900b23c544514059876a020c03e808105ea269c02c83cd12b1025e4698091121e0b2438987450df201f40408097134e0bd4451832d0d5a256204bc3410d16063433a89590a12057a048c68b0672210c04888c910990246285809680cb001c04c8065013602443eb409b8136142c0af8d0d0fba0b243888f271a621f1a04dc07d013620a40998825049a206204dc2c905a61c447938d6b1031019604c868b00fe01f41a087ff0cea057c28487eb031a083c032804b10061f5c149880c813302640af85090a16026c04f877f0e2e0b2405482a90fd502a6447820f110d027e339868b013e223c0c6806511323fc444f409f88160aa42f5894d1fe2255204dc8310552206a04cc9390f99025e0af8674809f0cf456d833305fe04fc02783bb0669022e1f783ba81130c1c0db899680eb001c7ba804a80e700b42f58557048a01ca017c02f0776090a039c5cb06f61732038c367131e021c68a406b868e001c054804a8047043401140678a120e2202ecc7b0881012e007803d95ca004c2d5801a801f2844003803d141a003c059800914160e0c31b89ff00ba281c02580671372141c34a85d300c2283a033c009141627fc02e8207140d017631b83ff00970ff47938bac801f003c5048a1104761e4c380803d141a0ff40f180b3000e31544ff403d8b36284201bc00b09d5006e009801b0b5228aa00dc01b145208f402e8012803700dc01e8b430026118c01e8a0100ce012c4f082b70ba600dc347801b000e079c0fc8d31140a1c147fe86f90d3617b4308809f143900f601b864b0026012c4f080911426001c31d82b5140a00f42568a2280cf2be401b404b809641bc231404b8026012c02ec597144d012e23187e70bde245c32f804b0a260c32025cdfb006d00f60098a1313c216bc28e800d1376114c12b8aea8037176400980370036024400381bd140100de2d780051455009e10f81b7083203da009c0270d0e004c4eb858b13b23d042ce89cc804f004c4eb859b13b9004e013801306062772013c04b002711844e880130d0e191c0338ae5139a275424b8037000e18ec20087c9004e274c25984df007a08f411c805d02f100f60098ae500d6273201bc0130d0e191c4ea89b513a2019c57289cd092e001c31d802713a601c44e780370286276a01bc01315ca27344ea8497000e18ec4e8802713a600dc3308595032a13644ec89cb076a024401e817880e3004c57289cd0bda0f3432f806b8b2a2762033c7c90bba174c2ef89cf13b6062c4e2403780262b944e689d509ba2742009c3a713ba001c4ea83fd03c600dc00989ce806f277400380370f261c0403340378cae190c01b406789f20f3426581db09d501862a5825c802b0bc400a405f820e0952022c505008901662f2841680ab154c27140238046))) (q (ReplayFast.packedGroup 6 0x198c003836f0c76007451b803b008619b401283f31dce1cac37e8707068e08b406e826b05c6056401f4043801a2924281850714a209444e1403b8066001a00ec9eb000e00cc003836f0c76003452486630a0a00941a3801514b2174c33686fd07fe3c9c15c82e31dae096c0214015801a2924331800706de18ec00a8a370142007400785dd07fe19b479386fd009e05741f681e305c60b3c11089eb0572009476b825b068e08b401d89c2809f003400a801d001e001c31d80a11492198c51b85dd0cda1bf40088a55009e0ffc793881707da0c640f1801305c631542d582cf140628ac11080550741013e2a88f0307da3eac0cd81e3045a3b5c4f54043845a00fe4e182cf007500760068015014228dc003803f14aa178400e811e807f003400a80a1146e001c1f681e30bba047a01ccfa714a1005600a8a5700c2162c52a401580221e0452a40118b3e2772006c00d0022010c52a400d80122944003863b146e142400a8a590cc2175c3368707146e29642eb8009001a001a00ac03f001e004452a801513d6179c2a58009102e12d406982b9009e0eec1c08037150600e2027c79505fe083201cc03f001e00241b780070c9e00e450181830f9500fe0088a5500122944003803f021a010c51b85090bba2242021c4b5001200dc11f403f801200dc79c4011807e28dc2f0800914a214241b780070ab2004425a8043006e131c0868891001e013c2334043801200dc161403f801200dc2ac8f3d06e100ce0f389dc805f085c4e140298016407a008ca550c7229642ea8a51146e1424330866d0e0e003651b8a510a1229645208037004212d479c893703ae04340808115027e01d2000c0010b3616a443885a706062732000c0590fc6000400887cc80031f1c00081e7000d000600080070c760ae403e808100861be439383790dee3c9c10082e90c3e056c01440018002207c40a809f0c760164000882b0022206c40a883f001a20ec25a8687005e057c33a8345010601f4040804300521bec330874710920b9c4188437013a0c94623402f902a0004006883b107e0244140882d0b3a1654420878106ed003602c8001105620fc008881b0a060032008c8150002020c017868700a6004441d883f103e20dc2818bb702be1d5c38b82c9201a20a2008c02f0fee016402988150d0e020c283815f0022246c48c8bb70eae1c5c80680ae8023141c0af8059005e014c40a80330d0e01fc041803f12c212c427b87570e2e0b248068010806701fc041807d117a22bc01988b9034e12c423a4053813e2052017c02f102a000402c868700a60174479833b00ad017602e8053102a00fe36c81a70db61ca401f405d805e2054000882900121a1c19d883f00af19d4771809102bd00be00087c1005e014e00487fc805f00bc03f80810db21b4c386831f068e247440a402f80b21f8a006c07d0102010c02e8f2d0de9000600080530dea3cb402b89830e1a0264487833d005e228c0068059124e017428289590d1203fc12489a680bb198c03f80830052185427b405780120032029c001005e228c02c806f124d00be00680090002015c4ac8053001a01ec041807d130600bc28287530e8a1dd403289b1050a091c03989a700ba17840518459076e24f4272806280cb00040a78375001a3fc413e89a680bb00bc796800100ae2564282866300fa020461b838880af000404389a70b3e21f2029c001121e000400680990e2a1d540178009130500be006800100fe020c4b984b109ee1a242828efb12b10036000899b11a6014c4c180570eae1c5c00682c9121d0036000800d11de234c4cd80531306140c331863b005e228c02b87550f4e0d8c038405780fe3e0c4b94053800200344778053081e243a029c0590002249c469863b005e228c4cd807f0102199416480970f561c3c386810d03c61c8c1fc806712b100be00088d30002266c01789830a06198c02c89270c7600a603e8081005100be000807f0102234c017890f0f56079c43e402f8002003420788ee801b00044698001133601ec00688a300a6243c02b85090a0625644c180a50d420c8409f8113022200ba02bc0010c76020c04080571362198437089a7010e25642eb8ff480af0004029890f050a269c063858b06ed014e0008059124e18ec03f866503820d2403b89590e1a019a006c00100b2249c03e808101360194382400180b2027c000800d0d0e083c02b8975094a014a02bc001041e1a1c02b850300a5015e4a4850500a7057c69740298bbe11e2006c001027e00a400682ff067a01ec32386870cea0e7c25a808b07010006014807b00fe02043238687000231ec029891d18d21c6406d808f1c2a0174280842902a237b402b895f04fd015e08b807f010216f402b806d1c26382c28f891b0572225202ec36b00b9023e2e481fe80bb01ec06882eb00fe020408b8e0d0726039407482f905ee0d52029c0010d0e191c014805303fe172463440538002014c014864700fa020448e8c690e3206842fa836d039e359417986350a7e17143e6804b101a001c1fb801280a731ec343817302de19d423284850b7a31a2000c6870c8e00a40a780b10002020c0408053123a023c0b9816f02d6068433a815f126213240648119083237546d7805d1c59023e634808300fe02047088029123a3c8c0ef84cf1c0a0a2c1bb86870c8e) (q (ReplayFast.packedGroup 5 0xd04348862b0c661f64269801f002e089c12783a90099007e25c81b706820a9c260897902fa02ac16680788007003450d8001146e295400183b71456002c15340038012000c086801d14b2003450d81b70682000451b85d701420c7400f817f011a11643a18f2713ca01d200fc01d00020c745248a55146e296409580150ea61d143ba80450c0a05d200ac01d0002292451b803b14b1000e52a800d14360d040db817d025625e40468001146e00945208009003a296451b85d71492028418e84b108b23fcc77040018002003450d801d14b2001c4088003002a27ac0178a550052007c011402f801a286c00183410a2900a6003800d14360074001801513d6296452a82a1003e0ba402585110e0a1bfc16986f90e1a09940b0831a802b1a4477d40038006003c0068a1b0672145434884d106e1000e0048003002a27ac0fe80071386007452c800d143629240968507052a1c4438a8f270db60ba40b28035054202341f44015801a3e7450d4003803a0434001802906e1004e0068a1b0d2200bc19f8ee303c6001c00987730e0e005400987730e0e003450d802f03c6001c413827510de315450140138026295400e8a5903c6067c1da800d143628dc1db8a2b004a002c02882a7020900be00981f6804b0ed41db81fb1455008e018804a8027078c0068a1b0046043400987050dfe3c9c37c870d007e003c19c80250a2a27ac017844b007100be51b89eb003a296433080070c7600ba01fc01d14b2174c0068a1b038e001c1698317003a29640068a1b13d6144413282950e4a09a4159834702aa051c4e1401383c6001c00a8007004a078c00e800d14360ce428a803f0ac2157c1718c55059e280c1ac886f00be27ec10181d3028e038c00982730332021201fc00d045e286a011c1e3000e1fec0068a1b038e008a012c00d038e286a011c75103c6007452c800d143627ac011800f0672145451b80250a5e06dc01c808d030e04ac09f8a49007741b45204039801a286c0db86f7003a29642e9826b056601e2012ca3713d61bdc36b800d1436270c0cc850d0536059c15981a500f1008e4f586f7003a29640f18265056e277200ec01d14ae165c4ee401d801a286c3458448802b3dc4025400d801a00460088a54801b005452c85d3001a292433180070c76007401280871386141c34a8f27004601d40068a490cc6001c00e8025010e270c283801514b2174c01183f303c618ec33685ef06760b7c01c4025803a17bc00a8a59001a292433180070c7628dc050831d07121d8c2118a57002616ac04a8a2a803b005452c800713d6007402583d513b900764f582b9002a29642e9800d1492) (ReplayFast.packedGroup 4 0xf400085a90166000c2cd80051541000e2d38002800b00140c280070cde1122003c2eb000a03840c24003860616a44e6400180120a1c0008a51000628dc00e8a590cc2001c31d800900b60ed401b90188013007452c800114a2000c51b85090bae001c0108a4080070004008803700d1000600180010016066400e8009063a28dc4e1850d14b2175c0098661000e003c006854314ae107400d8493015a115a006c00f000600040058199003a002418e8a49146e270c2868a590bae19840068a1b000e290425880150126006c24984570e860bec3ff8a02802b0024000801d00060054005819913d60c74009800704c200cc6ab400f803a00040018009002a002c0cc831d146e270c286801314b2295415085410602355c1308024801700740008009149228dc00189c3001a286c3488a59102e071c52a854106e2002c52084b1014e295c2fb83ab02622b740074015888a00b40158019096e0e92001c009003a000418e80a10006003450d81b7068228dc3488017076a0f1c00d80490e823cb400a812b02fa130c2058026802f000c0008013003a29640068a1b102e072c12f8569002e1324467810d0226007c2888023059a01ac0a340238d220904023401f811201041894017836e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23360 : (runProg 6 (evenMask 217) (s23360,get4 s23360 0) p23360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h90 h106 h107 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4026 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z4801 u12 12) u76 76),Z917,Z917⟩,⟨Z1831,(R Z5790 u107 107),Z1831,Z1831⟩,⟨(R u127 Z2869 127),(R Z7322 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z5030,Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z6745 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7623,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6843 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R Z703 u110 110),Z4635,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,(R Z5479 u107 107),Z1643,Z1643⟩,⟨(R Z2660 u116 116),Z7017,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z980 52),(R (R Z4841 u12 12) u76 76),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1871,Z5839,Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7383,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z4240,Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z5096 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6765,Z2074,Z2074⟩,⟨Z3352,Z7713,Z3352,Z3352⟩⟩,⟨⟨Z519,Z4451,Z519,Z519⟩,⟨(R Z1472 u30 30),(R Z5320 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2467,Z6874,Z2467,Z2467⟩,Z3614⟩,⟨⟨(R u71 Z745 71),Z4676,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),Z5562,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2680 52),Z7073,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1049,Z1049⟩,⟨Z1920,Z6335,Z1920,Z1920⟩,⟨(R u57 Z3021 57),Z7494,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4288 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z5165 u84 84),Z1222,Z1222⟩,⟨(R u106 Z2166 106),Z6794,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3413,Z7787,Z3413,Z3413⟩⟩,⟨⟨Z641,(R Z4518 u107 107),Z641,Z641⟩,⟨(R u126 Z1542 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6925,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3671⟩,⟨⟨(R Z809 u76 76),(R (R Z4746 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1746 106),Z5634,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2751,Z7175,Z2751,Z2751⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,(R Z4914 u84 84),Z1095,Z1095⟩,⟨Z1954,Z6722,Z1954,Z1954⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4338,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u90 90),Z5217,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R Z6819 u28 28),Z2250,Z2250⟩,Z3470⟩,⟨⟨(R Z675 u30 30),(R Z4595 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u127 Z1589 127),(R Z5434 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2605,Z6965,Z2605,Z2605⟩,Z3756⟩,⟨⟨(R u65 Z856 65),(R (R Z4772 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨(R u62 Z2789 62),Z7273,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4032 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R (R (R Z4817 u12 12) u76 76) u107 107),Z940,Z940⟩,⟨Z1836,(R Z5803 u107 107),Z1836,Z1836⟩,⟨(R u56 Z2888 56),(R Z7329 u111 111),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5060 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7637,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z6850,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3572⟩,⟨⟨(R u7 Z713 7),Z4650,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,Z5484,Z1650,Z1650⟩,⟨(R Z2664 u116 116),Z7037,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z989 52),(R (R Z4845 u12 12) u76 76),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1893,Z5853,Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z7416,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,(R Z4256 u90 90),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5125 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R Z6769 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3372,(R Z7741 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),Z4464,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1485,(R Z5336 u90 90),Z1485,Z1485⟩,⟨(R Z2478 u64 64),Z6892,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3618⟩,⟨⟨Z778,Z4688,Z778,Z778⟩,⟨(R u65 Z1695 65),Z5590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7100,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1060,(R (R Z4881 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1924,(R Z6535 u28 28),Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z7503,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4295 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),(R Z5178 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6799,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3425,Z7819,Z3425,Z3425⟩⟩,⟨⟨Z649,Z4527,Z649,Z649⟩,⟨Z1554,(R Z5393 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3679⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u106 Z1753 106),(R Z5654 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2761,Z7195,Z2761,Z2761⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4158 u84 84),Z141,Z141⟩,⟨(R Z1101 u30 30),(R Z4941 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1963,Z6727,Z1963,Z1963⟩,⟨(R u62 Z3182 62),Z7581,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4351,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5238 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2282 106),(R Z6826 u111 111),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3505⟩,⟨⟨Z679,(R Z4603 u107 107),Z679,Z679⟩,⟨(R u127 Z1597 127),Z5439,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2611 u122 122),Z6976,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3762⟩,⟨⟨Z877,(R (R Z4778 u12 12) u76 76),Z877,Z877⟩,⟨Z1818,(R Z5723 u107 107),Z1818,Z1818⟩,⟨(R u126 Z2806 126),Z7283,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4041 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z4824 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1857,Z5819,Z1857,Z1857⟩,⟨(R (R u56 Z2902 56) u64 64),Z7337,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z263,(R Z4218 u107 107),Z263,Z263⟩,⟨(R u7 Z1135 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z6755,Z2041,Z2041⟩,⟨(R u126 Z3306 126),Z7672,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4416,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5294,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2406,(R Z6860 u111 111),Z2406,Z2406⟩,Z3593⟩,⟨⟨(R u7 Z720 7),Z4656,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z5490,Z1654,Z1654⟩,⟨(R u52 Z2670 52),(R Z7050 u111 111),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R (R Z4852 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1899,Z5977,Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z7437,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4267 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5136 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R Z7750 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨(R Z1496 u125 125),(R (R Z5354 u90 90) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2498,Z6910,Z2498,Z2498⟩,Z3645⟩,⟨⟨Z788,Z4715,Z788,Z788⟩,⟨(R u65 Z1703 65),Z5601,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7121,Z2735,Z2735⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1073,(R (R Z4887 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1937,Z6609,Z1937,Z1937⟩,⟨(R u121 Z3059 121),Z7515,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4306 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R Z5185 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6809,Z2198,Z2198⟩,⟨Z3446,(R Z7827 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z653,Z4535,Z653,Z653⟩,⟨Z1564,(R Z5399 u90 90),Z1564,Z1564⟩,⟨(R u121 Z2544 121),Z6942,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3737⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5676 u107 107),Z1757,Z1757⟩,⟨Z2772,Z7220,Z2772,Z2772⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4167 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1106,Z4955,Z1106,Z1106⟩,⟨(R Z1974 u110 110),Z6737,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3203 126),(R (R Z7594 u28 28) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4364,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z5249 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,Z3521⟩,⟨⟨Z684,(R Z4614 u107 107),Z684,Z684⟩,⟨Z1614,Z5457,Z1614,Z1614⟩,⟨(R u52 Z2620 52),Z6986,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3782⟩,⟨⟨Z897,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z897,Z897⟩,⟨Z1822,Z5734,Z1822,Z1822⟩,⟨(R u126 Z2818 126),Z7298,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4051 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R (R Z4832 u12 12) u76 76),Z973,Z973⟩,⟨Z1866,Z5826,Z1866,Z1866⟩,⟨(R u57 Z2939 57),(R Z7367 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,Z4231,Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z6759,Z2058,Z2058⟩,⟨Z3328,(R Z7693 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z512,(R Z4435 u107 107),Z512,Z512⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R Z2426 u63 63),(R Z6866 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3608⟩,⟨⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,Z5499,Z1658,Z1658⟩,⟨(R u52 Z2675 52),Z7061,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4090,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1041,Z1041⟩,⟨Z1908,(R Z6195 u28 28),Z1908,Z1908⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7489,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4279 u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),(R Z5143 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6787,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3386,(R Z7759 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z629,Z4499,Z629,Z629⟩,⟨(R u126 Z1530 126),(R Z5361 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6920,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3663⟩,⟨⟨Z804,(R (R Z4737 u12 12) u76 76),Z804,Z804⟩,⟨(R u106 Z1740 106),Z5625,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2743,Z7152,Z2743,Z2743⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4899 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1949,Z6718,Z1949,Z1949⟩,⟨Z3107,(R Z7525 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5204 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6813,Z2212,Z2212⟩,Z3455⟩,⟨⟨Z663,Z4547,Z663,Z663⟩,⟨Z1580,(R Z5413 u90 90),Z1580,Z1580⟩,⟨Z2560,Z6959,Z2560,Z2560⟩,Z3750⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z5685,Z1773,Z1773⟩,⟨(R u62 Z2781 62),(R Z7248 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4175 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,Z4991,Z1112,Z1112⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3246 127),Z7613,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5261,Z1373,Z1373⟩,⟨Z2339,(R Z6839 u28 28),Z2339,Z2339⟩,Z3531⟩,⟨⟨Z695,Z4626,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5474 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z7002,Z2651,Z2651⟩,Z3805⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1826 52),Z5741,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2862 127),Z7309,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4027 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z4811 u12 12) u76 76),Z922,Z922⟩,⟨Z1833,(R Z5796 u107 107),Z1833,Z1833⟩,⟨(R Z2874 u120 120),Z7325,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4192 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5036,Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z6748,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7633 u28 28),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5279 u107 107),Z1390,Z1390⟩,⟨(R u62 Z2351 62),(R Z6844 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3566⟩,⟨⟨(R Z704 u110 110),Z4643,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1644,Z5481,Z1644,Z1644⟩,⟨(R Z2661 u116 116),Z7018,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R Z4842 u12 12) u76 76),Z982,Z982⟩,⟨Z1873,Z5841,Z1873,Z1873⟩,⟨(R u57 Z2946 57),Z7387,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,Z4247,Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5097 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u120 120),Z6766,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3353,Z7714,Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),Z4452,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1476,(R Z5321 u90 90),Z1476,Z1476⟩,⟨Z2469,(R Z6878 u111 111),Z2469,Z2469⟩,Z3615⟩,⟨⟨(R u71 Z748 71),Z4679,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2681 52),Z7075,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R (R Z4876 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1921,(R Z6363 u28 28),Z1921,Z1921⟩,⟨(R u57 Z3022 57),Z7495,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4291 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z5172 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2177 106),Z6795,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3415,Z7798,Z3415,Z3415⟩⟩,⟨⟨Z644,Z4522,Z644,Z644⟩,⟨(R u126 Z1546 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3674⟩,⟨⟨(R Z810 u76 76),(R (R Z4749 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1749 106),Z5636,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2755,Z7176,Z2755,Z2755⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4915 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1957,Z6723,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7571,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5218,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,Z6820,Z2259,Z2259⟩,Z3471⟩,⟨⟨(R Z676 u30 30),(R Z4598 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1592 127),Z5435,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6971,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3757⟩,⟨⟨Z864,(R (R (R Z4775 u12 12) u76 76) u107 107),Z864,Z864⟩,⟨(R Z1813 u107 107),Z5700,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2790 62),Z7274,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4034 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z4818 u12 12) u76 76),Z958,Z958⟩,⟨(R u52 Z1837 52),(R Z5805 u107 107),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2890 52) 56),Z7332,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5061 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6752,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7638,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4407,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5288,Z1427,Z1427⟩,⟨(R u62 Z2364 62),(R Z6853 u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3579⟩,⟨⟨(R u7 Z714 7),Z4651,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,Z5486,Z1651,Z1651⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7043 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z991 u28 28),(R (R Z4847 u12 12) u76 76),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z7427,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R Z4258 u90 90),Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5130 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),Z6770,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3373,(R Z7743 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4472,Z599,Z599⟩,⟨Z1487,(R Z5345 u90 90),Z1487,Z1487⟩,⟨(R Z2479 u64 64),Z6894,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3619⟩,⟨⟨(R Z779 u12 12),Z4695,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),Z5591,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7101,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R (R Z4883 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1926,(R Z6543 u28 28),Z1926,Z1926⟩,⟨(R u121 Z3048 121),Z7506,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4296 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5179 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6806,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3427,Z7822,Z3427,Z3427⟩⟩,⟨⟨Z650,Z4528,Z650,Z650⟩,⟨Z1555,(R Z5395 u90 90),Z1555,Z1555⟩,⟨(R u121 Z2538 121),Z6937,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3716⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5655,Z1754,Z1754⟩,⟨(R Z2767 u125 125),Z7203,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4160 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1102 u30 30),(R Z4945 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1966,Z6731,Z1966,Z1966⟩,⟨(R u62 Z3191 62),(R Z7590 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4354,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6829 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3512⟩,⟨⟨Z680,(R Z4606 u107 107),Z680,Z680⟩,⟨(R u127 Z1598 127),Z5447,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6977,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3763⟩,⟨⟨Z879,(R (R Z4782 u12 12) u76 76),Z879,Z879⟩,⟨Z1819,Z5726,Z1819,Z1819⟩,⟨(R u126 Z2807 126),Z7294,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4007 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4042 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R Z4826 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,Z5821,Z1859,Z1859⟩,⟨(R u57 Z2935 57),Z7338,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z265,Z4224,Z265,Z265⟩,⟨(R u7 Z1137 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2042 56),Z6756,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3319,Z7673,Z3319,Z3319⟩⟩,⟨⟨(R u106 Z484 106),Z4424,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5296,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z6863,Z2408,Z2408⟩,Z3594⟩,⟨⟨(R u7 Z722 7),Z4658,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1655,Z5492,Z1655,Z1655⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7055,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,(R (R Z4853 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1902,Z6001,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7446 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4270 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5140 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z6783 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3382,(R (R Z7751 u28 28) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z620,Z4487,Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z5355 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2499,Z6911,Z2499,Z2499⟩,Z3647⟩,⟨⟨Z794,Z4716,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z7130 u28 28),Z2738,Z2738⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R (R Z4890 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1939,Z6714,Z1939,Z1939⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4307 u90 90),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5196 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6810,Z2204,Z2204⟩,⟨Z3451,(R Z7831 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z654,Z4536,Z654,Z654⟩,⟨Z1565,(R Z5401 u90 90),Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z6948,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1758 106),(R Z5678 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7228 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4168 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z4959,Z1108,Z1108⟩,⟨(R Z1975 u110 110),(R Z6738 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7596 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4371,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,Z5252,Z1368,Z1368⟩,⟨Z2316,Z6833,Z2316,Z2316⟩,Z3524⟩,⟨⟨Z686,(R Z4615 u107 107),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5459,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),(R Z6994 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3783⟩,⟨⟨Z909,(R (R (R Z4791 u12 12) u76 76) u90 90),Z909,Z909⟩,⟨Z1823,Z5736,Z1823,Z1823⟩,⟨(R Z2821 u120 120),Z7300,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z974 52),(R (R Z4836 u12 12) u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1867 u116 116),Z5828,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2941 57),Z7370,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,Z4232,Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,Z6760,Z2061,Z2061⟩,⟨Z3335,Z7698,Z3335,Z3335⟩⟩,⟨⟨(R Z514 u12 12),Z4443,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1469 u30 30),Z5303,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2427 u63 63),Z6868,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3610⟩,⟨⟨(R u71 Z736 71),Z4667,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5504,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7064,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1044,Z1044⟩,⟨Z1911,Z6245,Z1911,Z1911⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7490,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4282 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1200 56),(R Z5144 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2126 121),Z6789,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R (R Z7763 u28 28) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z631,Z4506,Z631,Z631⟩,⟨(R u126 Z1535 126),(R Z5365 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6922 u28 28),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3666⟩,⟨⟨(R Z805 u76 76),(R (R Z4739 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1741,Z5626,Z1741,Z1741⟩,⟨Z2744,Z7153,Z2744,Z2744⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4910 u84 84),Z1082,Z1082⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7526 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4328,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5213 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z6815 u111 111),Z2242,Z2242⟩,Z3456⟩,⟨⟨Z665,Z4548,Z665,Z665⟩,⟨(R u127 Z1583 127),Z5425,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2585,Z6960,Z2585,Z2585⟩,Z3752⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z5689,Z1787,Z1787⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7250 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4176 u84 84),Z194,Z194⟩,⟨Z1114,Z4994,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3255 127),Z7614,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4396,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6840 u28 28),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3533⟩,⟨⟨(R Z700 u110 110),Z4628,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1637,(R Z5475 u107 107),Z1637,Z1637⟩,⟨Z2652,(R Z7006 u111 111),Z2652,Z2652⟩,Z3806⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4795 u12 12) u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z5743,Z1827,Z1827⟩,⟨(R u127 Z2865 127),(R Z7310 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4028 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R (R Z4814 u12 12) u76 76),Z926,Z926⟩,⟨(R u52 Z1834 52),(R Z5798 u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7326,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4198,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z6749,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7634,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4403,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5283 u107 107),Z1391,Z1391⟩,⟨(R u62 Z2356 62),(R (R Z6845 u28 28) u111 111),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3568⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨Z1646,Z5482,Z1646,Z1646⟩,⟨(R Z2662 u116 116),(R Z7019 u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z983 52),(R (R Z4843 u12 12) u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1876,Z5845,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z7404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,Z4248,Z293,Z293⟩,⟨(R u71 Z1165 71),(R Z5108 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,Z6767,Z2078,Z2078⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4455,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1481,(R Z5323 u90 90),Z1481,Z1481⟩,⟨(R Z2475 u64 64),(R Z6882 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3616⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5573,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2682 52),Z7078,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R (R Z4877 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1922,(R Z6455 u28 28),Z1922,Z1922⟩,⟨(R u57 Z3034 57),Z7501,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4292 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5173 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6796 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3417,Z7799,Z3417,Z3417⟩⟩,⟨⟨Z646,Z4523,Z646,Z646⟩,⟨(R Z1547 u90 90),(R Z5390 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2524 57),Z6927,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5639,Z1750,Z1750⟩,⟨Z2757,(R Z7178 u28 28),Z2757,Z2757⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4916 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1960,Z6724,Z1960,Z1960⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7577,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4344,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5220,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2279 106),Z6822,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3472⟩,⟨⟨(R Z677 u30 30),(R Z4600 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u127 Z1594 127),Z5436,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6972 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3759⟩,⟨⟨Z869,(R (R Z4776 u12 12) u76 76),Z869,Z869⟩,⟨(R Z1815 u107 107),Z5703,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2792 62),(R Z7275 u111 111),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4035 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R (R Z4820 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1838 52),(R Z5812 u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z7333 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨Z1128,(R Z5062 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z6753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3302 126),(R Z7646 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,Z4408,Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5290,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2368 62),Z6856,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3589⟩,⟨⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z5488,Z1652,Z1652⟩,⟨(R u52 Z2668 52),Z7044,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4075,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z4850 u12 12) u76 76) u107 107),Z1023,Z1023⟩,⟨Z1895,Z5858,Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z7428,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z297,(R Z4260 u90 90),Z297,Z297⟩,⟨(R u71 Z1172 71),(R Z5132 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u120 120),Z6772,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3375,(R (R Z7745 u28 28) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4478 u107 107),Z609,Z609⟩,⟨Z1490,(R Z5350 u90 90),Z1490,Z1490⟩,⟨(R Z2480 u64 64),Z6897,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3620⟩,⟨⟨(R Z780 u12 12),Z4703,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2686 52),(R Z7108 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z4884 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1928,(R Z6555 u28 28),Z1928,Z1928⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7512 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4299 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5181 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2194,Z6807,Z2194,Z2194⟩,⟨Z3428,Z7823,Z3428,Z3428⟩⟩,⟨⟨Z651,Z4531,Z651,Z651⟩,⟨Z1556,(R Z5397 u90 90),Z1556,Z1556⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1755 106),Z5661,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2770 u125 125),Z7204,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4162 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R Z4946 u90 90),Z1103,Z1103⟩,⟨(R Z1971 u110 110),Z6732,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7591 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4356,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨Z2295,Z6830,Z2295,Z2295⟩,Z3517⟩,⟨⟨Z681,(R Z4607 u107 107),Z681,Z681⟩,⟨Z1600,(R Z5455 u107 107),Z1600,Z1600⟩,⟨Z2613,Z6981,Z2613,Z2613⟩,Z3778⟩,⟨⟨Z881,(R (R (R Z4787 u12 12) u76 76) u90 90),Z881,Z881⟩,⟨Z1820,Z5730,Z1820,Z1820⟩,⟨(R u126 Z2815 126),Z7295,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4043 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z4829 u12 12) u76 76) u107 107),Z969,Z969⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,⟨(R u57 Z2936 57),(R Z7340 u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z266,Z4227,Z266,Z266⟩,⟨(R u7 Z1139 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2044 56),Z6757,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3323,Z7674,Z3323,Z3323⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4427,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5298,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2412,Z6864,Z2412,Z2412⟩,Z3595⟩,⟨⟨(R u7 Z723 7),Z4659,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z5494,Z1656,Z1656⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z7058 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4086 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z4854 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1903,Z6047,Z1903,Z1903⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7454,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4272 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R Z5141 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6785,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3384,(R Z7753 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z621,Z4491,Z621,Z621⟩,⟨(R Z1498 u125 125),(R Z5356 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2500,Z6918,Z2500,Z2500⟩,Z3651⟩,⟨⟨Z799,(R (R (R Z4733 u12 12) u76 76) u84 84),Z799,Z799⟩,⟨Z1712,(R Z5618 u107 107),Z1712,Z1712⟩,⟨Z2740,Z7138,Z2740,Z2740⟩,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4126 u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4892 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1945,Z6715,Z1945,Z1945⟩,⟨(R u52 Z3079 52),(R Z7523 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4308 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,⟨Z3452,Z7833,Z3452,Z3452⟩⟩,⟨⟨Z657,Z4539,Z657,Z657⟩,⟨Z1574,(R Z5404 u90 90),Z1574,Z1574⟩,⟨(R u121 Z2550 121),(R Z6949 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5682,Z1761,Z1761⟩,⟨(R u62 Z2777 62),Z7232,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4171 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1109,Z4960,Z1109,Z1109⟩,⟨(R Z1976 u110 110),Z6739,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7605,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4379,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2318,Z6834,Z2318,Z2318⟩,Z3527⟩,⟨⟨Z689,Z4623,Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z6995 u28 28),Z2629,Z2629⟩,Z3801⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1824 52),Z5738,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2825,Z7303,Z2825,Z2825⟩,(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4058 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R (R Z4838 u12 12) u76 76),Z976,Z976⟩,⟨(R Z1868 u116 116),Z5833,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2942 57),Z7377,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,Z4235,Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R Z5084 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,(R Z6761 u111 111),Z2067,Z2067⟩,⟨Z3339,Z7705,Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),Z4447,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1470 u30 30),Z5308,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z6869,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R u71 Z739 71),Z4668,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5521,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7065 u111 111),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1046,Z1046⟩,⟨Z1914,Z6271,Z1914,Z1914⟩,⟨Z3018,(R Z7491 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),(R Z5146 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2128 121),(R Z6790 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z7777,Z3390,Z3390⟩⟩,⟨⟨Z632,Z4507,Z632,Z632⟩,⟨(R u126 Z1536 126),(R Z5366 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2506 u110 110),Z6923,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3668⟩,⟨⟨(R Z806 u76 76),(R (R Z4743 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 Z1743 106),Z5628,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2748,Z7154,Z2748,Z2748⟩,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4140 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,(R (R Z4912 u84 84) u107 107),Z1086,Z1086⟩,⟨Z1951,Z6720,Z1951,Z1951⟩,⟨(R (R Z3119 u116 116) u122 122),Z7547,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4334 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5215,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,Z6817,Z2247,Z2247⟩,Z3458⟩,⟨⟨Z667,(R Z4590 u107 107),Z667,Z667⟩,⟨(R u127 Z1586 127),Z5431,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2592,(R Z6961 u28 28),Z2592,Z2592⟩,Z3753⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7253 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4183 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6743,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7617,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4398,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z5263,Z1378,Z1378⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6841 u28 28),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3534⟩,⟨⟨(R Z701 u110 110),Z4630,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1638,(R Z5476 u107 107),Z1638,Z1638⟩,⟨Z2655,Z7009,Z2655,Z2655⟩,Z3808⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1828 52),Z5745,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u127 Z2866 127),Z7313,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4030 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R (R Z4815 u12 12) u76 76),Z938,Z938⟩,⟨(R u52 Z1835 52),(R Z5800 u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7328,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4199,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z5043,Z1125,Z1125⟩,⟨(R u71 Z2013 71),Z6750,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7636,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4404,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨(R u62 Z2358 62),Z6849,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3570⟩,⟨⟨(R u7 Z710 7),Z4649,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5483,Z1649,Z1649⟩,⟨(R Z2663 u116 116),(R Z7024 u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z986 52),(R (R Z4844 u12 12) u76 76),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,⟨(R u57 Z2948 57),(R Z7413 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z294,(R Z4254 u90 90),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5122 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u120 120),Z6768,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3357,(R Z7737 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4463,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1484,(R (R Z5331 u90 90) u107 107),Z1484,Z1484⟩,⟨(R Z2477 u64 64),(R Z6891 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3617⟩,⟨⟨Z774,Z4687,Z774,Z774⟩,⟨(R u65 Z1694 65),(R Z5589 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7095,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R (R Z4879 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1923,Z6471,Z1923,Z1923⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7502 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4294 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5174 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6797,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3422,(R Z7800 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z647,Z4524,Z647,Z647⟩,⟨Z1553,(R Z5391 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2525 57),Z6928,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),Z5641,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2758,Z7181,Z2758,Z2758⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4155 u84 84) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4919 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1962,Z6725,Z1962,Z1962⟩,⟨(R u62 Z3181 62),(R Z7578 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4348,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u28 28),Z5223,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u106 Z2280 106),Z6823,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3500⟩,⟨⟨(R Z678 u30 30),(R Z4602 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u127 Z1595 127),Z5437,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6975,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3761⟩,⟨⟨Z875,(R (R Z4777 u12 12) u76 76),Z875,Z875⟩,⟨(R Z1817 u107 107),(R Z5719 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2803 126),(R Z7280 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z4822 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1855,Z5817,Z1855,Z1855⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7336,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z261,Z4211,Z261,Z261⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨Z2030,(R Z6754 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3303 126),Z7668,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4415,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5292,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,Z6858,Z2402,Z2402⟩,Z3591⟩,⟨⟨(R u7 Z719 7),Z4655,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,Z5489,Z1653,Z1653⟩,⟨(R u52 Z2669 52),Z7046,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (R Z4851 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1898,Z5864,Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z7434 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,(R Z4263 u90 90),Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z5133 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨Z3378,(R Z7749 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z615,Z4484,Z615,Z615⟩,⟨(R Z1495 u125 125),(R Z5352 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2497,Z6901,Z2497,Z2497⟩,Z3642⟩,⟨⟨(R Z783 u12 12),Z4704,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),Z5600,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z7112,Z2719,Z2719⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z4885 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1931,(R (R Z6559 u28 28) u111 111),Z1931,Z1931⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7513,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4300 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5183 u84 84),Z1235,Z1235⟩,⟨Z2196,(R Z6808 u28 28),Z2196,Z2196⟩,⟨Z3441,(R Z7824 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z652,Z4532,Z652,Z652⟩,⟨Z1558,(R Z5398 u90 90),Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6940,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1756 106),(R Z5673 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2771 u125 125),(R Z7217 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4164 u84 84),Z164,Z164⟩,⟨Z1105,(R Z4947 u90 90),Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z6735,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3201 126),(R Z7593 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4363,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z5247,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2304,Z6831,Z2304,Z2304⟩,Z3519⟩,⟨⟨Z683,(R Z4608 u107 107),Z683,Z683⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨(R u52 Z2619 52),Z6985,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3780⟩,⟨⟨Z882,(R (R (R Z4788 u12 12) u76 76) u90 90),Z882,Z882⟩,⟨(R u52 Z1821 52),Z5732,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2816 126),(R Z7297 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4044 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R Z4830 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1865 u116 116),Z5824,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2938 57),Z7347,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z267,Z4228,Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),Z6758,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3326,(R Z7690 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z509,(R Z4434 u107 107),Z509,Z509⟩,⟨Z1447,Z5299,Z1447,Z1447⟩,⟨Z2423,Z6865,Z2423,Z2423⟩,Z3596⟩,⟨⟨(R u7 Z725 7),Z4660,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,Z5495,Z1657,Z1657⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7059,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4087 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z4857 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1905,Z6053,Z1905,Z1905⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7479,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4278 u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1195 56),(R Z5142 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6786,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3385,(R Z7755 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z628,Z4495,Z628,Z628⟩,⟨(R Z1499 u125 125),(R Z5359 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6919,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3661⟩,⟨⟨Z800,(R (R (R Z4735 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨Z1724,(R Z5623 u107 107),Z1724,Z1724⟩,⟨Z2741,(R Z7142 u111 111),Z2741,Z2741⟩,Z3919⟩⟩,⟨⟨⟨Z88,(R (R Z4127 u84 84) u90 90),Z88,Z88⟩,⟨Z1077,(R (R Z4896 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1948,Z6717,Z1948,Z1948⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7524 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4314,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5202 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6812,Z2210,Z2210⟩,Z3454⟩,⟨⟨Z661,Z4540,Z661,Z661⟩,⟨(R Z1579 u63 63),(R Z5406 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2551 121),Z6953,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,Z5683,Z1770,Z1770⟩,⟨(R u62 Z2780 62),Z7241,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4172 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1110,Z4961,Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z6740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3244 127),Z7612,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z387,(R Z4386 u107 107),Z387,Z387⟩,⟨Z1372,Z5256,Z1372,Z1372⟩,⟨Z2320,Z6835,Z2320,Z2320⟩,Z3530⟩,⟨⟨Z690,Z4624,Z690,Z690⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5473 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩,Z3803⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4793 u12 12) u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z5739,Z1825,Z1825⟩,⟨(R u56 Z2826 56),Z7308,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z977 52),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1870 u116 116),Z5838,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2944 57),Z7378,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z271,Z4239,Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5095 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6764,Z2071,Z2071⟩,⟨Z3351,Z7708,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u12 12),Z4448,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1471 u30 30),(R (R Z5318 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,(R Z6871 u111 111),Z2463,Z2463⟩,Z3613⟩,⟨⟨(R u71 Z742 71),Z4675,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5525,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7072 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4095,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R (R (R Z4872 u12 12) u76 76) u107 107),Z1047,Z1047⟩,⟨Z1919,Z6331,Z1919,Z1919⟩,⟨(R u57 Z3020 57),Z7492,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4286 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5159 u84 84) u107 107),Z1210,Z1210⟩,⟨(R u106 Z2164 106),Z6793,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3412,Z7778,Z3412,Z3412⟩⟩,⟨⟨Z635,Z4508,Z635,Z635⟩,⟨(R u126 Z1541 126),(R Z5371 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6924,Z2507,Z2507⟩,Z3670⟩,⟨⟨(R Z807 u76 76),(R (R Z4744 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1744,Z5632,Z1744,Z1744⟩,⟨Z2749,(R Z7155 u111 111),Z2749,Z2749⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z4913 u84 84),Z1088,Z1088⟩,⟨Z1953,(R Z6721 u28 28),Z1953,Z1953⟩,⟨(R Z3120 u122 122),Z7567,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4336 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5216,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,Z6818,Z2248,Z2248⟩,Z3469⟩,⟨⟨Z674,(R Z4594 u107 107),Z674,Z674⟩,⟨(R u127 Z1588 127),Z5432,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2593,Z6964,Z2593,Z2593⟩,Z3754⟩,⟨⟨(R u65 Z854 65),(R (R Z4771 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5693,Z1791,Z1791⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7254 u28 28) u111 111),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5023 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1993 7),Z6744,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7622,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4399,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,Z5264,Z1388,Z1388⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6842 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3563⟩,⟨⟨(R Z702 u110 110),Z4631,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1640,(R Z5477 u107 107),Z1640,Z1640⟩,⟨Z2656,Z7016,Z2656,Z2656⟩,Z3809⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4799 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1830 52),Z5748,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u127 Z2868 127),Z7320,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23360 ok23360)
