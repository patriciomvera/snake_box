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
private def s25832 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 125358956118106) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 936849887495585812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892455)) (node (node (lf 106507) (lf 837764098019508268) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 891797396467007514) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 7674728328156437577760) (lf 119311039013001) (lf 119311039013001)) (lf 892973)) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 7453178234893030866952) (lf 105564995944592) (lf 105564995944592)) (node (lf 13893198023) (lf 972888582535184458) (lf 13893198023) (lf 13893198023)) (lf 1007709)) (node (node (lf 8043618172539944263818) (lf 125351037157416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864795044787617948) (lf 972852292611670024) (lf 864795044787617948) (lf 864795044787617948)) (lf 104576584825608357357961290) (lf 3211559))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 9150593966940080570422) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495621) (lf 7969714098252183502870) (lf 13490495621) (lf 13490495621)) (lf 1071983720075411622)) (node (node (lf 112711552868493) (lf 15033491552) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 12349038686) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 7010528450110397169700) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994831)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 828752500516749320) (lf 101717107957911) (lf 101717107957911)) (lf 8265082710607389065360) (lf 2105537)) (node (node (lf 103914386186381) (lf 123156845821996) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 8781316788803793485836) (lf 12953575583) (lf 12953575583)) (lf 53332690001951) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 9150566955237920948296) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 7305793441184017317910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8120999977)) (node (node (lf 647199) (lf 1053944576715079738) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 7305541231908302716936) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947140) (lf 909828290939273254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 811091)) (node (node (lf 86871553228934) (lf 900814488306286632) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 828755799051681800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14497235140) (lf 3211529)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 7969714092754625363980) (lf 106115691421857) (lf 106115691421857)) (lf 123709622460577) (lf 3227973))) (node (node (node (lf 319495) (lf 1138728) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 9150639028225121796196) (lf 3288670217) (lf 3288670217)) (node (lf 44535120437257) (lf 828753601236353050) (lf 44535120437257) (lf 44535120437257)) (lf 131407411962059)) (node (node (lf 1695919) (lf 1026932874555457612) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 6124994647185017716744) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 8781541985277836836906) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130743)) (node (node (lf 50031738740763) (lf 1116992771199516712) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399583387) (lf 101164197330952) (lf 103916399583387) (lf 103916399583387)) (lf 66526426882121) (lf 3227927)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 7969687075554907602964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15504007363) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 126458870415456) (lf 3422871587) (lf 3422871587)) (node (lf 97926681079912863791333380) (lf 7969885233938512265236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 56631493189671)) (node (node (lf 1155211) (lf 12214919222) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 972865488697360416) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 7969885240535582031904) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906726117)) (node (node (lf 11879587985) (lf 1117019160485757030) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 6493974564656153624584) (lf 12282388643) (lf 12282388643)) (node (lf 5436465225) (lf 7969885260326791331908) (lf 5436465225) (lf 5436465225)) (lf 1941693)) (node (node (lf 18143888236565) (lf 1053962166686400552) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244511) (lf 6051198665889813790732) (lf 35738356244511) (lf 35738356244511)) (lf 14698561690) (lf 3326247))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 9150593969139103825978) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543813) (lf 7231862349700968775702) (lf 15369543813) (lf 15369543813)) (lf 843877)) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 972891876573773904) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314800843) (lf 7453277329477995986980) (lf 129207314800843) (lf 129207314800843)) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 8412580074508629049372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7674584199774221926408) (lf 135802102669479) (lf 135802102669479)) (lf 1008921229187940496) (lf 3187075)) (node (node (lf 103914386137229) (lf 9150449846254446313516) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 6051225687487578062860) (lf 12819325103) (lf 12819325103)) (lf 12913153249393488019486) (lf 3244351))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 8634103157169387765832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 7674755344256643710998) (lf 1646665) (lf 1646665)) (lf 598057)) (node (node (lf 1187975) (lf 105562176667712) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 6124985639985762959368) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 1071957877524906022) (lf 130306155323595) (lf 130306155323595)) (lf 2023603)) (node (node (lf 2214780949) (lf 12214255656) (lf 2214780949) (lf 2214780949)) (node (lf 136352328261814) (lf 828759097586614280) (lf 136352328261814) (lf 136352328261814)) (lf 52232775721031) (lf 3195149)) (node (node (lf 6375858207) (lf 12482953274) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 828759097855049740) (lf 106115691323553) (lf 106115691323553)) (lf 123709555343520) (lf 3227975))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 666609718516678668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 828752502127362080) (lf 48933703852041) (lf 48933703852041)) (lf 1071986469458690250)) (node (node (lf 2214731789) (lf 119855827861590) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 7231799291609604079624) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465223) (lf 7305793455477668479024) (lf 5436465223) (lf 5436465223)) (lf 2039929)) (node (node (lf 85232590957989897410068490) (lf 1008911876090232872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 7674728314962298044424) (lf 102816351084699) (lf 102816351084699)) (lf 6510288969) (lf 3195163)) (node (node (lf 123705863954589) (lf 128656283091016) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 7231844334202947633172) (lf 4765294659) (lf 4765294659)) (lf 8634112179769926238370) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 136354743648356) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 8781587009179482718228) (lf 13490495683) (lf 13490495683)) (lf 131407143526567)) (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 101166479269930) (lf 59926403964941) (lf 59926403964941)) (node (lf 58829979623499) (lf 936836689732173856) (lf 58829979623499) (lf 58829979623499)) (lf 15906676909)) (node (node (lf 1543675923) (lf 864776894657396764) (lf 1543675923) (lf 1543675923)) (node (lf 837769598262853778) (lf 7305631303900850290696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 101553310987325458780586000) (lf 7969903275824812474438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577847487)) (node (node (lf 10478164982626875817996) (lf 1117018059967332392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405495) (lf 828743704692031500) (lf 106115691405495) (lf 106115691405495)) (lf 6510321755) (lf 3457325))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 9150593972437638709312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 828755799991205910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991335)) (node (node (lf 7527046286980976582794) (lf 16644137080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 5682227753418909384712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478226456714) (lf 7305676356389798494246) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7449747505)) (node (node (lf 85771907383428) (lf 8043681221830785957916) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 7010510420318724866056) (lf 105015642742935) (lf 105015642742935)) (lf 1728707) (lf 3252619)) (node (node (lf 846763051944411276) (lf 8634103141776224976940) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7084410014100092207262) (lf 7969687071156861091852) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332690018337) (lf 3375425))) (node (node (node (lf 11074117765) (lf 1105931) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9150566957436944203852) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 6493974574551758274586) (lf 40136939708425) (lf 40136939708425)) (lf 61030076604459)) (node (node (lf 1302667) (lf 1116998269764829248) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 7305577260705321746440) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 7969885243834116915238) (lf 130305886871693) (lf 130305886871693)) (lf 135255098540210)) (node (node (lf 5972959255) (lf 13690830888) (lf 5972959255) (lf 5972959255)) (node (lf 1531963) (lf 7674638242969750470664) (lf 1531963) (lf 1531963)) (lf 47834326425623) (lf 3326221)) (node (node (lf 10671579287) (lf 112163071557696) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 6493929535256949604372) (lf 106115557105825) (lf 106115557105825)) (lf 1859683) (lf 3162443))) (node (node (node (lf 4899282953) (lf 125353386082344) (lf 4899282953) (lf 4899282953)) (node (lf 102816082665643) (lf 792710508083281932) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 7305658338692754096160) (lf 119310502125765) (lf 119310502125765)) (lf 1071985919098699946)) (node (node (lf 3288473609) (lf 126453166162006) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 7969669054559328321544) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6375989323) (lf 7674755358550294872112) (lf 6375989323) (lf 6375989323)) (lf 140754200477912)) (node (node (lf 102814874558611) (lf 1026930672914726952) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 7969885227341442498568) (lf 846779546229620890) (lf 846779546229620890)) (lf 16711950553) (lf 3326235)) (node (node (lf 123708011454621) (lf 123158993305676) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 720657310548230164) (lf 13624713411) (lf 13624713411)) (lf 130307497681093) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1008906378532274230) (lf 15235080355) (lf 15235080355)) (node (lf 13758963909) (lf 6493974572352735019030) (lf 13758963909) (lf 13758963909)) (lf 131407143297191)) (node (node (lf 81000834017446539126980612) (lf 13691347020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 909823889604427824) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385788735498) (lf 828753601907441700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449960551)) (node (node (lf 10403094675) (lf 1116978477548240924) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 720650713478463496) (lf 65425170161687) (lf 65425170161687)) (node (lf 114912724066449) (lf 8781587036667273412678) (lf 114912724066449) (lf 114912724066449)) (lf 17181819070)) (node (node (lf 88521223397517) (lf 105564659515436) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 7453151215494289850380) (lf 106115691372719) (lf 106115691372719)) (lf 6510321693) (lf 3260721))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1053952271081717832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 909828289865531414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 6912811049)) (node (node (lf 647185) (lf 1035927979182309430) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 6272523563778688778248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 7674638259462424887334) (lf 44535388921925) (lf 44535388921925)) (lf 958563)) (node (node (lf 5838921751) (lf 8412724189696705167388) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 7674593206973476683784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564352197) (lf 3350935)) (node (node (lf 2214846487) (lf 112162400469046) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 7231844329804901122060) (lf 175926223028256) (lf 175926223028256)) (lf 12986944728738600517664) (lf 3506497))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 1026943867054456918) (lf 2751782921) (lf 2751782921)) (node (lf 5973286983) (lf 7969714100451206758426) (lf 5973286983) (lf 5973286983)) (lf 109412288167125515646877738)) (node (node (lf 1433735) (lf 1117002667811340360) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 666607517949919240) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 7453277332776530870314) (lf 130305886822541) (lf 130305886822541)) (lf 8121147447)) (node (node (lf 5972860937) (lf 15435874344) (lf 5972860937) (lf 5972860937)) (node (lf 11585104751532957909018) (lf 891813890416492552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1777753) (lf 3260687)) (node (node (lf 2214830097) (lf 125357211287616) (lf 2214830097) (lf 2214830097)) (node (lf 141300197630113) (lf 675621314274443284) (lf 141300197630113) (lf 141300197630113)) (lf 15772459235) (lf 3293515))) (node (node (node (lf 900799099506311300) (lf 128652189450280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 101165137092630) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502125705) (lf 891813892027105312) (lf 119310502125705) (lf 119310502125705)) (lf 7315742797)) (node (node (lf 5436219409) (lf 1117012563684425818) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 6272586614173472079880) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449862223) (lf 936857586492899398) (lf 7449862223) (lf 7449862223)) (lf 1007723)) (node (node (lf 120409073901723) (lf 1026932871938015272) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 7969903241739952013320) (lf 12685107357) (lf 12685107357)) (lf 1794139) (lf 3277089)) (node (node (lf 1008911880453079196) (lf 15301640278) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161600707) (lf 7305658332095684329492) (lf 14161600707) (lf 14161600707)) (lf 129757741858980) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 972878684514615316) (lf 1613893) (lf 1613893)) (lf 7449927751)) (node (node (lf 221195) (lf 94567060389932) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 792721503199559712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 972891882211819716) (lf 882793494203629600) (lf 972891882211819716) (lf 972891882211819716)) (lf 7315693645)) (node (node (lf 10805715081) (lf 1035953267949748324) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 7674539163777948139528) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 972891881070067792) (lf 16040714443) (lf 16040714443)) (lf 1711434936395595868)) (node (node (lf 8043618171440365453450) (lf 126450683002920) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 5534689831825006821388) (lf 1564735) (lf 1564735)) (lf 104576584825608357357961242) (lf 3227943))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 8265042167208377647162) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369609413) (lf 720658410059857942) (lf 15369609413) (lf 15369609413)) (lf 1108012517094375590)) (node (node (lf 95118293049477) (lf 15033524320) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 936857581996605510) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206375243971) (lf 828759099465662500) (lf 129206375243971) (lf 129206375243971)) (lf 16040943823)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 7010501413119470108680) (lf 105015777091751) (lf 105015777091751)) (lf 941365585509941392) (lf 17249018081)) (node (node (lf 88521223348365) (lf 125355869110316) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 6051207673089068548108) (lf 105015911309487) (lf 105015911309487)) (lf 52232909938767) (lf 3473723))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8634085142770878251080) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 7674728322658879438870) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 6778593321)) (node (node (lf 647215) (lf 1116994971229945914) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 7453115184498247565320) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114947084) (lf 936849888703545382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 111830139851395718072385586)) (node (node (lf 100065692762246) (lf 1026915279751708712) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 7305676339897124077576) (lf 136902151184567) (lf 136902151184567)) (lf 14497235092) (lf 3227913)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 6493992581253686394892) (lf 106115691389105) (lf 106115691389105)) (lf 141302345441441) (lf 3342661))) (node (node (node (lf 581639) (lf 100064618266664) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9150639029324633423974) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 7305658335394219212826) (lf 48933166948361) (lf 48933166948361)) (lf 131407411962027)) (node (node (lf 7600842271574581133446) (lf 1035940073810214988) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 6272568599774962565128) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027648652) (lf 891813893100847152) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023655)) (node (node (lf 85231410240267290920763402) (lf 1008908577555300392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 7305766411889671651336) (lf 105015911276715) (lf 105015911276715)) (lf 5973401673) (lf 3277079)) (node (node (lf 6510092321) (lf 123158724870216) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933327044768) (lf 6051252713483388846100) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15504007331) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3490145) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 128657893703776) (lf 6644097059) (lf 6644097059)) (node (lf 11953940559313576148996) (lf 891794096388620308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 61029808136231)) (node (node (lf 1269899) (lf 12214951990) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 91267317612582) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819656) (lf 891800693458386976) (lf 972891882211819656) (lf 972891882211819656)) (lf 15906726093)) (node (node (lf 14027071633) (lf 1117019160754192486) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 828750301493461000) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 891820484667686980) (lf 5436448841) (lf 5436448841)) (lf 17181802684)) (node (node (lf 18143888236557) (lf 1026943867054456872) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 6124985642184786214924) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14698496154) (lf 3162411))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 900825484362317888) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412634141899923931268) (lf 828753600967917590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121016421)) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 130849736343646) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 882806693040783396) (lf 129207314768067) (lf 129207314768067)) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 8633941003393546321948) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 6272640657369000624136) (lf 135802102669463) (lf 135802102669463)) (lf 1728595) (lf 3195139)) (node (node (lf 720662262378037388) (lf 8412616112101741101100) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325087) (lf 828747003226963980) (lf 12819325087) (lf 12819325087)) (lf 12913148743045081579550) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 9150611991234194735176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 7969930271034297679894) (lf 44535120453701) (lf 44535120453701)) (lf 8120770601)) (node (node (lf 1302673) (lf 1026926277217255488) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 6493920521460625080328) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 7305793449980110340134) (lf 114912724082829) (lf 114912724082829)) (lf 1859795)) (node (node (lf 1543675913) (lf 12482723880) (lf 1543675913) (lf 1543675913)) (node (lf 16644513974) (lf 7231916385199915925512) (lf 16644513974) (lf 16644513974)) (lf 52232775720983) (lf 3244301)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 891813890684928012) (lf 141300197744801) (lf 141300197744801)) (lf 140752589619360) (lf 3260743))) (node (node (node (lf 1630343) (lf 109960491499560) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 666609718919331852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416009) (lf 7231862355198526914592) (lf 5436416009) (lf 5436416009)) (lf 1071986469458690218)) (node (node (lf 3288473613) (lf 123154362794070) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 7305586267904576503816) (lf 3288703017) (lf 3288703017)) (node (lf 6376005711) (lf 7969876242132420296752) (lf 6376005711) (lf 6376005711)) (lf 1693419988264583256)) (node (node (lf 87421711769747) (lf 1026926274868150312) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 882780300064096264) (lf 855787295844221098) (lf 855787295844221098)) (lf 8120967257) (lf 3244315)) (node (node (lf 123708011454623) (lf 136352864600136) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 7305631310497920057364) (lf 5033730115) (lf 5033730115)) (lf 1876069) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 6125012669280108625942) (lf 13758931139) (lf 13758931139)) (lf 127008828350631)) (node (node (lf 42334217805837) (lf 12886040640) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 909820591069544490) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 972865486751203360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906480301)) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 7453205256490795139080) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 8781560015069509140550) (lf 114912858317001) (lf 114912858317001)) (lf 17181884654)) (node (node (lf 10478164980977407000588) (lf 1053968763756265512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405487) (lf 7010429357724455305228) (lf 106115691405487) (lf 106115691405487)) (lf 6241869901) (lf 3522861))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 8043699260418551283784) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 828759098526138390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 843849)) (node (node (lf 7527046286980775231620) (lf 900819990092513334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 5903588682303826657288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058123378647646346) (lf 8781415882289246978086) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 663601)) (node (node (lf 1237015) (lf 8265042150715703230492) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 7231871349203642138632) (lf 135802505322663) (lf 135802505322663)) (lf 1728659) (lf 3285391)) (node (node (lf 846764701413179532) (lf 9150611975841031946284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 6051252709085342334988) (lf 1581121) (lf 1581121)) (lf 53332689952801) (lf 3408193))) (node (node (node (lf 13221601413) (lf 9060401163) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 9150593979034708475980) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852103) (lf 7231844337501482516506) (lf 48933703852103) (lf 48933703852103)) (lf 109412288176133265261609034)) (node (node (lf 1433739) (lf 109960223178824) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 7453151213295266594824) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 8781541983078813581350) (lf 130306155323589) (lf 130306155323589)) (lf 991349)) (node (node (lf 5972877321) (lf 14630469672) (lf 5972877321) (lf 5972877321)) (node (lf 34638576050203) (lf 7969786148149640167432) (lf 34638576050203) (lf 34638576050203)) (lf 52232641372183) (lf 3162383)) (node (node (lf 12819095707) (lf 12885606464) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 828744804740546580) (lf 106115288670369) (lf 106115288670369)) (lf 7181475939) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 125353654517800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 792710508485935116) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 7674593220167616217120) (lf 110514274869385) (lf 110514274869385)) (lf 1941613)) (node (node (lf 5435957257) (lf 136348502523990) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 675614717204676616) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 891820490707484740) (lf 7449731147) (lf 7449731147)) (lf 140754200477880)) (node (node (lf 120407060603027) (lf 1035937872303685672) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 891787499318853640) (lf 855786745484361882) (lf 855786745484361882)) (lf 16711885001) (lf 3473693)) (node (node (lf 123708011454609) (lf 136353133035596) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 6272631656766815633428) (lf 14161584323) (lf 14161584323)) (lf 125909316706469) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1026920777310191670) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 828750302432985110) (lf 125907840344261) (lf 125907840344261)) (lf 135805189808295)) (node (node (lf 112709673787525) (lf 1106006) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 936845487771353136) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 7010510435711887654948) (lf 113813212455107) (lf 113813212455107)) (lf 7449927727)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 6125057697579801018376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556881) (lf 972886377472131142) (lf 123709085556881) (lf 123709085556881)) (lf 16510730430)) (node (node (lf 103914654638235) (lf 109962706092076) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691372703) (lf 7674512144379207122956) (lf 106115691372703) (lf 106115691372703)) (lf 6241755165) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1117002666804428872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007083520195) (lf 936849887629803542) (lf 127007083520195) (lf 127007083520195)) (lf 991333)) (node (node (lf 385035) (lf 1053942377691824182) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 6493884492663606050824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 855785095410728998) (lf 44535388921869) (lf 44535388921869)) (lf 958547)) (node (node (lf 84023517546408279781031942) (lf 9150593952646429409308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 747672311242735624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564352149) (lf 3482023)) (node (node (lf 4228128799) (lf 12214517814) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 7305631306099873546252) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 12986944728738332016672) (lf 3522881))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 1117015860944044118) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 6272631660065350516762) (lf 48933166964745) (lf 48933166964745)) (lf 131407546245323)) (node (node (lf 1695879) (lf 1117002668079775816) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 5682272789415183171592) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697860) (lf 7674638261661448142890) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7986667575)) (node (node (lf 5972959241) (lf 15704342568) (lf 5972959241) (lf 5972959241)) (node (lf 11585104749883086422042) (lf 909828288926007304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332287348809) (lf 3293455)) (node (node (lf 4362346525) (lf 136352327729216) (lf 4362346525) (lf 4362346525)) (node (lf 7121298999747529801888) (lf 6051225691885624573972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15369789635) (lf 3342667))) (node (node (node (lf 109960357789828) (lf 136348502523944) (lf 109960357789828) (lf 109960357789828)) (node (lf 129205167055019) (lf 936831193717538838) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311039013061) (lf 909828290536620064) (lf 119311039013061) (lf 119311039013061)) (lf 7315742765)) (node (node (lf 9731940489) (lf 1026943869403299936) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 828747002958528520) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027448523) (lf 972886383511928902) (lf 14027448523) (lf 14027448523)) (lf 1007707)) (node (node (lf 120409073868947) (lf 1053954470104891432) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 909801897828368392) (lf 12953559213) (lf 12953559213)) (lf 52233044189259) (lf 3178789)) (node (node (lf 8265006124671624773776) (lf 15704342614) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 6494019607249497178132) (lf 15235342531) (lf 15235342531)) (lf 125909249589412) (lf 3211615))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 7674728321559367811092) (lf 55530505183301) (lf 55530505183301)) (lf 7449927719)) (node (node (lf 352267) (lf 1026915282369413164) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 792721503602212896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 7453376406470775062560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315693613)) (node (node (lf 11879456905) (lf 1053967666459263076) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 7969687068957837836296) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 118759604600920) (lf 16040714439) (lf 16040714439)) (lf 2105581)) (node (node (lf 8043618172539877081226) (lf 136347495612456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 5682263784414951669772) (lf 35738356244535) (lf 35738356244535)) (lf 104576584816600607743361050) (lf 3260711))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 981886979388653626) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931077) (lf 6272631657866327261206) (lf 13758931077) (lf 13758931077)) (lf 1108016365720617126)) (node (node (lf 112710479093893) (lf 15301959780) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 108859503657030) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314784459) (lf 7010555471708161441828) (lf 129207314784459) (lf 129207314784459)) (lf 16040943791)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 7231862342004387381256) (lf 105015777091735) (lf 105015777091735)) (lf 1008921229322190992) (lf 17249018049)) (node (node (lf 103914654638229) (lf 136350985551916) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911309471) (lf 6272568601973985820684) (lf 105015911309471) (lf 105015911309471)) (lf 105784551419033653416149022) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 9150593976835685220424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177416278150) (lf 7674737329858134196246) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 991305)) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 7969624018563054534664) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939109294114897932) (lf 972878685722574886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023651)) (node (node (lf 100066162565254) (lf 1035922479140667432) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886417590) (lf 7453250292487068925960) (lf 12886417590) (lf 12886417590)) (lf 14094467220) (lf 3326217)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 828753600296828940) (lf 106115691389089) (lf 106115691389089)) (lf 141302345375905) (lf 3162439))) (node (node (node (lf 1122439) (lf 102263909990440) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 720650715021967368) (lf 58826892337187) (lf 58826892337187)) (node (lf 4899512329) (lf 828755800259641370) (lf 4899512329) (lf 4899512329)) (lf 131407411765419)) (node (node (lf 1187857) (lf 1053954472319729740) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 6493929528659879837704) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 972878686393663536) (lf 1695823) (lf 1695823)) (lf 2023607)) (node (node (lf 85232590831888008332066826) (lf 105558888153128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 7305793433487435923464) (lf 105015911276699) (lf 105015911276699)) (lf 8120901719) (lf 3326231)) (node (node (lf 87046201075363972919820304) (lf 125357748158536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 6493974571253223391252) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15772442819) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 7674755343157132083220) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 65427854647335)) (node (node (lf 1400971) (lf 12483354682) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 792727000757698602) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211803272) (lf 7674755349754201849888) (lf 972891882211803272) (lf 972891882211803272)) (lf 15906726061)) (node (node (lf 14027202705) (lf 1117021359777448042) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 7010483398720960593928) (lf 12550824099) (lf 12550824099)) (node (lf 6510223437) (lf 7674755369545411149892) (lf 6510223437) (lf 6510223437)) (lf 17249001663)) (node (node (lf 15944730714125) (lf 1117015860944044072) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 6272559594774731063308) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 120410617757850) (lf 3195179))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1026926274868330560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 7674593214670058078230) (lf 1630279) (lf 1630279)) (lf 6913040457)) (node (node (lf 7526974222789667537028) (lf 15704612970) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 5460866824533992112136) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 891813892295540772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 909393)) (node (node (lf 10537312403) (lf 9150449837458353291292) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 6494001586253917896712) (lf 105015642841255) (lf 105015642841255)) (lf 6107619411) (lf 3219847)) (node (node (lf 846764701413228692) (lf 8486403088396713525292) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819292335) (lf 7231817308207136849932) (lf 12819292335) (lf 12819292335)) (lf 1843297) (lf 3309887))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 9150620998433449492552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 972859989193064470) (lf 48933166964805) (lf 48933166964805)) (lf 1925227)) (node (node (lf 1433745) (lf 1035933476472012864) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 828743704423596040) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 7453376409769309945894) (lf 130305886871749) (lf 130305886871749)) (lf 1859763)) (node (node (lf 5972877333) (lf 12885426216) (lf 5972877333) (lf 5972877333)) (node (lf 136352328261814) (lf 7305703361494888349704) (lf 136352328261814) (lf 136352328261814)) (lf 48934106488855) (lf 3260685)) (node (node (lf 10805829783) (lf 136351925076026) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 936849886958714892) (lf 106115557171377) (lf 106115557171377)) (lf 140752589553824) (lf 3293511))) (node (node (node (lf 1122313) (lf 9060401192) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 720652914045222924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973286921) (lf 6494001599448057430048) (lf 5973286921) (lf 5973286921)) (lf 1071986469458493610)) (node (node (lf 5435957261) (lf 125353386082390) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 7453160220494521352200) (lf 4362477613) (lf 4362477613)) (node (lf 7449747535) (lf 7674737344151785357360) (lf 7449747535) (lf 7449747535)) (lf 136905775325369)) (node (node (lf 102815008792731) (lf 1116998268757737512) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 7453376393276635529224) (lf 855787295844221082) (lf 855787295844221082)) (lf 8120901705) (lf 3277083)) (node (node (lf 106113677893777) (lf 13690912844) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 7674566191972782178324) (lf 5033746499) (lf 5033746499)) (lf 6778560549) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 828747003898052630) (lf 125907840311491) (lf 125907840311491)) (lf 135805726941383)) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 936842188833816618) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99740291179273090748661770) (lf 6272640672762163413028) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1067481769849749676)) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 7674566185375712411656) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709085573325) (lf 7969930297422576746566) (lf 123709085573325) (lf 123709085573325)) (lf 140753999085758)) (node (node (lf 10478164982626875768844) (lf 1117019159478976552) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405471) (lf 7231790286609372577804) (lf 106115691405471) (lf 106115691405471)) (lf 6241869853) (lf 3178801))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 9150503904843137646664) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 7969786155846221561878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 843817)) (node (node (lf 253969) (lf 918834388870463542) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 6051162634893771505672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058124478159274122) (lf 828759099599880230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657385143260282928)) (node (node (lf 5838659603) (lf 9150503880653881835548) (lf 5838659603) (lf 5838659603)) (node (lf 135801968320663) (lf 7305658325498614562824) (lf 135801968320663) (lf 135801968320663)) (lf 14698569923) (lf 3318163)) (node (node (lf 1302559) (lf 9150638997438796218412) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 6493974566855176880140) (lf 35738356162593) (lf 35738356162593)) (lf 53332287299617) (lf 3440961))) (node (node (node (lf 11074183301) (lf 10470121500) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 9150611993433217990732) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416071) (lf 7305631313796454940698) (lf 5436416071) (lf 5436416071)) (lf 109412288176133265261609002)) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 7674512142180183867400) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 8781559997477323096102) (lf 114912724033677) (lf 114912724033677)) (lf 958565)) (node (node (lf 2214764553) (lf 15033172008) (lf 2214764553) (lf 2214764553)) (node (lf 32439015923739) (lf 855785093397463048) (lf 32439015923739) (lf 32439015923739)) (lf 103367511432038939215151174) (lf 3211535)) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 7305586274501646270484) (lf 141300197695665) (lf 141300197695665)) (lf 7181492323) (lf 3244363))) (node (node (node (lf 79174032212100) (lf 126452897726504) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 101164465954828) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013063) (lf 747685505382268960) (lf 119311039013063) (lf 119311039013063)) (lf 893035)) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 5903651732698609958920) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 936856486981271620) (lf 6375989319) (lf 6375989319)) (lf 1153058410315055288)) (node (node (lf 120409073885339) (lf 1117002666804314152) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 8781541966586139164680) (lf 12953559227) (lf 12953559227)) (lf 136904298930377) (lf 3490077)) (node (node (lf 864779649745649808) (lf 14630469718) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235326147) (lf 6493992585651732906004) (lf 15235326147) (lf 15235326147)) (lf 130307497435301) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1116992771199778870) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 7305631311597431685142) (lf 112713432342661) (lf 112713432342661)) (lf 1108016365720846534)) (node (node (lf 95118293082253) (lf 1138774) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 104465953677374) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 7674593222366639472676) (lf 120410416455883) (lf 120410416455883)) (lf 13503516619794991923246)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 6272631650169745866760) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085524113) (lf 7969930299621600002122) (lf 123709085524113) (lf 123709085524113)) (lf 2105593)) (node (node (lf 86322065875085) (lf 11543429164) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575607) (lf 7969660049559096819724) (lf 12953575607) (lf 12953575607)) (lf 53332690034775) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 8486484168583169130568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 972878684648833046) (lf 127007486189767) (lf 127007486189767)) (lf 827465)) (node (node (lf 385031) (lf 1116992772206690358) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 828739306377019400) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 882806693175001126) (lf 42336231399437) (lf 42336231399437)) (lf 958515)) (node (node (lf 100615985488019) (lf 11543085096) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8781397851398063046664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14161584277) (lf 3383707)) (node (node (lf 6375612447) (lf 119858981978166) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 7453205258689818394636) (lf 175926222913568) (lf 175926222913568)) (lf 12986944727638820388896) (lf 3547567))) (node (node (node (lf 73735) (lf 94567328481320) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 9150593986731289870426) (lf 3288670245) (lf 3288670245)) (node (lf 4899528713) (lf 6493992588950267789338) (lf 4899528713) (lf 4899528713)) (lf 131407546245291)) (node (node (lf 1433759) (lf 981896878281670732) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 5903633718300100444168) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 909828291207708714) (lf 936861435992506508) (lf 936861435992506508)) (lf 2040055)) (node (node (lf 1269787) (lf 16643981352) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 936849886690279432) (lf 105016045559979) (lf 105016045559979)) (lf 66526963769431) (lf 3326223)) (node (node (lf 6509830173) (lf 112163608428616) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545776) (lf 7231817312605183361044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15369789603) (lf 3375437))) (node (node (node (lf 109960827576454) (lf 136348770959400) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167022243) (lf 972859991139221526) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455598217) (lf 972878685319921696) (lf 114912455598217) (lf 114912455598217)) (lf 893029)) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 7231817306008113594376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 108863999950918) (lf 14027448519) (lf 14027448519)) (lf 1007675)) (node (node (lf 6862900449933387776138) (lf 1117004865827602472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 7969930263337716285448) (lf 12953559197) (lf 12953559197)) (lf 52232909905995) (lf 3195173)) (node (node (lf 1008911880453079184) (lf 16643981398) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 7305703368091958116372) (lf 14161633475) (lf 14161633475)) (lf 1062975421309026468) (lf 3244383))))) (node (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 7674737328758622568468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 6912794663)) (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 101165808132128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936859236700815496) (lf 7674737335355692335136) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315497005)) (node (node (lf 14026940553) (lf 1117018061242564708) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 6125039683181291503624) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 7674737355146901635140) (lf 1712209) (lf 1712209)) (lf 2105533)) (node (node (lf 1286173) (lf 1035947767908483112) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 5903624713299868942348) (lf 35738356244527) (lf 35738356244527)) (lf 14698561738) (lf 3309863))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1026922976333447226) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 6493992586751244533782) (lf 125907840311429) (lf 125907840311429)) (lf 9076870067985174806694)) (node (node (lf 112711552835717) (lf 15436144742) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 936859781019861066) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 7305703376888051138596) (lf 120410416439491) (lf 120410416439491)) (lf 16040911055)) (node (node (lf 14161240211) (lf 7379562406379015110684) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 7305649318299359805448) (lf 101717107859607) (lf 101717107859607)) (lf 1008921229322158224) (lf 17248821441)) (node (node (lf 103914654638221) (lf 8412580083304722071596) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325111) (lf 6493929530858903093260) (lf 12819325111) (lf 12819325111)) (lf 12913153249393756454942) (lf 3211583))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 8486529204579442917448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177349128326) (lf 7969885235038023893014) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 991273)) (node (node (lf 1187979) (lf 900825487650652224) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 5534689829625983565832) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 101166210596902) (lf 114912724082885) (lf 114912724082885)) (lf 2023635)) (node (node (lf 819742003734659206) (lf 1116987273641295912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 765686709752250376) (lf 136352328261814) (lf 136352328261814)) (lf 14497120404) (lf 3178765)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 7305658327697637818380) (lf 141300197744825) (lf 141300197744825)) (lf 140752589619408) (lf 3211591))) (node (node (node (lf 1237127) (lf 105562176487464) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 101164197568520) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973352521) (lf 7674728324857902694426) (lf 5973352521) (lf 5973352521)) (lf 129207851638955)) (node (node (lf 1140957193) (lf 1117004866834595916) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 828744803935240200) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 7305766433879904206896) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 85232590957989897477251082) (lf 981890277923356712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 7453367386077380771848) (lf 105015911211163) (lf 105015911211163)) (lf 66526963769417) (lf 3162395)) (node (node (lf 106113677910173) (lf 126457259802696) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 828750302298767380) (lf 1597507) (lf 1597507)) (lf 15772442787) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3539297) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 7969930269934786052116) (lf 112713432342723) (lf 112713432342723)) (lf 131407143526599)) (node (node (lf 1663115) (lf 12483387450) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 101166479220778) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7969930276531855818784) (lf 1663051) (lf 1663051)) (lf 15906676941)) (node (node (lf 1204243) (lf 10469310492) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 7231844327605877866504) (lf 12550824083) (lf 12550824083)) (node (lf 6510223433) (lf 936856480941473860) (lf 6510223433) (lf 6510223433)) (lf 17248936127)) (node (node (lf 18143888187405) (lf 1035953265466703912) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 6493920523659648335884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 120410617757850) (lf 3309867))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 8412724209487914467392) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630687899719) (lf 6494019608349008805910) (lf 56630687899719) (lf 56630687899719)) (lf 6913040425)) (node (node (lf 7527046280383705464964) (lf 16644104312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 5534653800828964536328) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 828755801064947750) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 909361)) (node (node (lf 10537312389) (lf 7527172387765978988572) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 828753600028393480) (lf 105015642841239) (lf 105015642841239)) (lf 1794259) (lf 3227907)) (node (node (lf 846764701413228684) (lf 8633995055385167888428) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292319) (lf 7305604284502109274124) (lf 12819292319) (lf 12819292319)) (lf 53332690018385) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 9150639012831959007304) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528773) (lf 6051252716781923729434) (lf 4899528773) (lf 4899528773)) (lf 59930564976683)) (node (node (lf 1695889) (lf 1035933476740448320) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 7231790284410349322248) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 7674737338654227218470) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 2214780937) (lf 13422362664) (lf 2214780937) (lf 2214780937)) (node (lf 16644571321) (lf 7453277314084833198088) (lf 16644571321) (lf 16644571321)) (lf 52232641470535) (lf 3293453)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 7969885229540465754124) (lf 106115557171361) (lf 106115557171361)) (lf 1153045214162190496) (lf 3342663))) (node (node (node (lf 2751602697) (lf 123154362794024) (lf 2751602697) (lf 2751602697)) (node (lf 90068884532267569981440010) (lf 720652914447876108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 828753601639006240) (lf 114912455614661) (lf 114912455614661)) (lf 1062978719843958954)) (node (node (lf 2214731785) (lf 126452897726550) (lf 2214731785) (lf 2214731785)) (node (lf 4362477609) (lf 7674521149379438624776) (lf 4362477609) (lf 4362477609)) (node (lf 5302214727) (lf 7969885249331675054128) (lf 5302214727) (lf 5302214727)) (lf 141303956054201)) (node (node (lf 120407194837147) (lf 981894675969933352) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 7674737322161552801800) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101272265) (lf 3293467)) (node (node (lf 123705863938193) (lf 119860458373196) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 7969714097152671875092) (lf 13356277955) (lf 13356277955)) (lf 107598678076771388835266596) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 7379562420672666271798) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 6125039690877872898070) (lf 15369543875) (lf 15369543875)) (lf 135805726941351)) (node (node (lf 81000833945388945089052676) (lf 13422911560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 101166881873968) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 99740291233317385855918090) (lf 6494001601647080685604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1957999)) (node (node (lf 10134659219) (lf 1035913683047612444) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 7969714090555602108424) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 936857580453101638) (lf 123709085556937) (lf 123709085556937)) (lf 17181884606)) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 7305577262904345001996) (lf 12953575611) (lf 12953575611)) (lf 6510321741) (lf 3244337))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1008916274136924232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 891813891356016662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121016361)) (node (node (lf 385041) (lf 981884783653765174) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 6124949611188743929864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 7305703377987562766374) (lf 1679437) (lf 1679437)) (lf 974965)) (node (node (lf 5838725143) (lf 9150566931048665137180) (lf 5838725143) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 7453232278088559411208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14698569875) (lf 3326211)) (node (node (lf 2214846491) (lf 105565330604086) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 828750301761896460) (lf 175926223028272) (lf 175926223028272)) (lf 12986944728738600517712) (lf 3473729))) (node (node (node (lf 13221666949) (lf 819740903148535836) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 9150639015030982262860) (lf 3288670247) (lf 3288670247)) (node (lf 44535120453641) (lf 7674566195271317061658) (lf 44535120453641) (lf 44535120453641)) (lf 109412288176133265261412394)) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 7969660047360073564168) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323533) (lf 8781587019075087368230) (lf 130306155323533) (lf 130306155323533)) (lf 8121147479)) (node (node (lf 5972959253) (lf 15301640232) (lf 5972959253) (lf 5972959253)) (node (lf 11585104751532957909034) (lf 882806691161735176) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 103367511432038939215151126) (lf 3244303)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 7674521155976508391444) (lf 141300197695649) (lf 141300197695649)) (lf 15504023779) (lf 3260747))) (node (node (node (lf 900799099506311300) (lf 126453166161960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 101165002874900) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 882806692772347936) (lf 114912455614601) (lf 114912455614601)) (lf 7315742821)) (node (node (lf 5436088337) (lf 1117012563415990362) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 6125012661583527231496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 972885284000301124) (lf 7449731143) (lf 7449731143)) (lf 140754200232120)) (node (node (lf 102815008776339) (lf 1008918473160097832) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 7674755336560062316552) (lf 12685107373) (lf 12685107373)) (lf 136354476007624) (lf 3522845)) (node (node (lf 1008894837821505680) (lf 15033172054) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 828753600833699860) (lf 13624729795) (lf 13624729795)) (lf 129757741859012) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3260783) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8412724203990356328502) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 7674566193072293806102) (lf 15369576645) (lf 15369576645)) (lf 1108016365720846502)) (node (node (lf 112710479126669) (lf 14630871130) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 108864000188486) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 6494019616045590200356) (lf 129206509478091) (lf 129206509478091)) (lf 16040943847)) (node (node (lf 10403111059) (lf 112160655638556) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 6493992579054663139336) (lf 101717107957927) (lf 101717107957927)) (lf 1008921229322191048) (lf 2105569)) (node (node (lf 103914386186389) (lf 119858310889516) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 666609716973174796) (lf 12953575599) (lf 12953575599)) (lf 53332690001999) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8634058121173113978952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927851487757353094) (lf 101165136855062) (lf 927851487757353094) (lf 927851487757353094)) (lf 827433)) (node (node (lf 385055) (lf 1026922978950807610) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 7231754255613330292744) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 891813892429758502) (lf 44535388872717) (lf 44535388872717)) (lf 974947)) (node (node (lf 819742003734659206) (lf 837764092583575592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 6494019600652427411464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564237461) (lf 3178761)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 7674566187574735667212) (lf 106115691421881) (lf 106115691421881)) (lf 141302345441489) (lf 3195205))) (node (node (node (lf 188423) (lf 1105960) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 9150621013826612281444) (lf 2751766537) (lf 2751766537)) (node (lf 5436416069) (lf 828752501724708890) (lf 5436416069) (lf 5436416069)) (lf 130307900137643)) (node (node (lf 1695903) (lf 1008918476045942860) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 6051207670890045292552) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697804) (lf 7969885246033140170794) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712130791)) (node (node (lf 50031738724379) (lf 1026920777309929512) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 972878683709308936) (lf 105016045559963) (lf 105016045559963)) (lf 6510288983) (lf 3211543)) (node (node (lf 53328528777233) (lf 13422477384) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 7305604288900155785236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15772475619) (lf 3457357))) (node (node (node (lf 1138699) (lf 11543863340) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 765696606900404250) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502109321) (lf 7305793446681575456800) (lf 119310502109321) (lf 119310502109321)) (lf 893005)) (node (node (lf 11879456909) (lf 1035951068926492768) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 7305604282303086018568) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040730831) (lf 1071965575314260038) (lf 16040730831) (lf 16040730831)) (lf 1007725)) (node (node (lf 8043492070650799079562) (lf 123151745466408) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 936823495592640520) (lf 12684992669) (lf 12684992669)) (lf 52232909840411) (lf 3162407)) (node (node (lf 1008911880453062800) (lf 123159932829786) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 7674638249566820237332) (lf 15235375299) (lf 15235375299)) (lf 129757741613220) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p25832 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22405680ab03ea3554349837b056539560fb8e5103e9051603381449aab03f404480ad015607dc0fa8693055a355209fc067039a04fa729c2c301ea0ed41784e518e4e0dec6994e118d26136a704c04701f635822d1c5a31c220e3a223c06b088d1ea63b087a88f5b0ddc1b7478790021eb21f1ce090f0d0f6e1f1870707b51f6e3d787da9b0b012c6c24767907a1d9a727c069039a0c9c09f4e4d85aa0bea725c1cd01c51e363c6826e9a77023469d475980ca012c03c40c58eb20312724c04b1ac5391e08684fd01c539163bf80989c87038c01381409c830b6417f4e3f8f8a1cfa71ec7690f8d1d5606287d30ea938761f68e1c9ba337440624dbb858e36ea69ec59b1a7938ee0868e388fa720fc3e94e39811a0b4c07144b1811e12c23a9c05d018a1d4c41e873f00e6000c6de44b5811e12d271bc06905aa038a71ac4610a2138c60e080831c6138ce06780e105f538c608a83171ba5389671284b49c5f00dc04c4e2d819e0bfa398c0f109de1cc2714c4e700ba0fb47144e2b80ba38a622b84329c4f03c427a86070e611d5e3ab80c49c4b009407147578eae1d0c0394e238b82149a3aec75d018938860658e1f81ba0bea70ec65109311cc6130845d06330174398431586320c5469e4e1b8ea603126decdbd0471384670880c49c33170423a85269c2f01540984e158e861e5a709c1b5019603741c683b305fd37466e8823c9c231d643d5c8210f551cce00980c50e661caa3c7c8010f1d050e03381429c1b019c08b8e0c8f8320bc3e04e0f841e0ada706c1cd02811f3e3d787ce9c170f0c17f440d905e1f042064d7f834635fa704c8010edd1dfe3bf80c49c0f01441508e05841e08a26e3c7550189058e1a980c51b8e058a701cdf7077937361068dcc9bdb01546f6426986a609a22c1c5910a5a16742c1482980d220a2700c08504d137fe17483bc9bfb107c2fb47a1908a1e826fdc10905fd37e63f487af0ea110fe03584fd07de10fa3a7c78f10021d3a6f3c2d505fd0a9e04480ff054e379a6fbc79f0f6937d616a82449be71c0c4198845108537c621185fc906b019c08b814290530b5441447f3908a1fca3cfc83710691d6e3ad80c48e7b0edc39e879e9b7303f46dc4def89fe038a39cc0fb0e7137b610682288f1b0314399878c8f1720f43c54783905e1e0a3a1c82f0e85374e02f80c51ba604ea6f5c84f0f3d37a608585c103f91d2641f87489a7b1b0c3818d3d1059379e02880aa9bcb1e046f1c83f0f1937466e887829bbb07c41f24dcf80c237723bfc753107a1d1a39cc089008e02aa39ac7cf018a1ce43ae47298efe1e1c39487350e7e1f346e747c98eae0312398c0c50ea61d5c39487310e7e1f246e7cdcf00e5378641787c89bbf1e1c40087cc9bbb081c11c4ddb834607d26ecc3ed0aa610e203ac04900e9375e0478dd589f6038a3b0c82f0ec1374e3b08dd1905e1d5a6e7c005086536e604481a31b7137361708dcb80d20c8c122476d90421db26e0cdc10efd372641e877e8ed320fc3b447c5907a1f126e3c7690e6720fc3aa472d82ca1da43b6872d0e661d543eb80c5000e124a6e2c76d10421f5a0c0c08b0301370e06582f68ec71d8c41087849b8320f439f4233811a08ca6dfc7350f0d205642288149b7b1e1c06287350eb508ce16e8282845708ac00d82329b77081c11b479585e203143ca883d0ea536e602780aa9b6f01a41708829841a091203dc06500f51cee39d88289b6b01ac1f784429b6700746d8c0310451353e0268d4e908321043814daf8a0e136a0c2c08b030936b610b82190da136ae2b986f09b53027c2714da78a5e369620c85409b4714bc2a147b19ad200ca39ec73d0f611e6e427879a8dd71b4c375431b82720c6a6d0c6dd0e291fc642787f09b3f07c42e747eb909e1faa6cec36d06de0c341404d9b805a00bc2f44d99813e07bc0d74d97843a0b7c1404d958db6157c09c85569b270b7413f4d9185b60a026c7c68f0846136a6c6c5710e461bc2294c68b094a136a28fc51f019e14a26c5c71d0de50846108820f06e136261b68371011a083c16e8280853f083c14f827e9b0f0e5c1b64d8580ca041403a4d83823604c26c0c08f0a020fdc25a4d7f822e04c26becd7d16fa11545b846f78e461bda6bec46708b22dba6bdc131005a08ba6bcc37706e135de3908d7586f61c2a6b9c0cf01be07da6b8c06b087d01de032810300ed35be3e58d6d90421d8a6b5c0d501b600ca6b4c21104261b426b3c06b0a0210fa6b2c0650216120403b4d6382063586032807483ff040c032847f00ed07e60ff80cb03f1357e2ba86f69abb1b7437a4d5b80ca041403c4d598212355e1e982fe8b8b17143854d558e4e1c2a6a6c08f07e235326a9c4fd00d611bc1f784409aa3019427e84770881353e032810708fa01da6a6c4c709f612b26a5c4fd08ee10fa6a4c703076e210c42287b29a8f1b642b586ea9a8b1a4c6a1c37f0e1535061be870a9a7f160438187f11a7b213c4204d3b85be0a0a69cc21504fd34de37d86790922195a69ac7030f2220ac4244d338d261c2a698c6fb0b2612442c24d2f8da61b5c2b286ea9a5b049c0bf4d2b8d961b1c311861d05c60912694c6d30db21baa693c5310a6600ca692c6fd060a0e141ab4d238b221bec2ce852d0b01348633f859709810a5617686810529347e285850f14a5) (q (ReplayFast.packedGroup 6 0x18ec4ab4f418e4a1c2a79fc11902f93cf620c85469e771b2c2fb4f398a5e150279bc5711b453cd61fb84409e671a443854f31820202ba797c5910b713cb629785449e5705d40d84f298a5e204e21185448caf19ec42088130cad3c9e20f85469e4b20b440c86589e4709dc6bc4f218bb219a278fc4a50b0d3c763ba88469e37201c2db4f198806150278bc1750b113c562ee80329e27078c2de44c38cfe130a788c12f0a893c3e2ee85db00653c362528f0b8a5e161a784c1751e0f14bc2c44df78d8e161a0f7cdf7077107a60f781e901c53c1634983770e153c0e40c882c9e0309dc3354eff86ea1c2a77ec27706d53bee10782809df337cc375419183c2064277bc5d30cb13bd628186aa9de701843e68de11b7e1f2400582389de3021c27987d09ddf022407e80e29ddb00641144eeb87de11c46b84ee980a602b2773c353071d3b963a487c69dc70fb422e8ee1886638fe71f80729dbf017c2a9883d1ade04ea76ec18f01290e2e16183b507153b6e01e80f104c211940394cef8bbe19a2675c0eb097a010c4274ce999d633bc2318ce899d7114422d8cea977b3b6c58980e717793b6e07780e915853b6602380ac9daf0b6476ac4ff0d553b4e08f813e9da31a4c2704ecf85ae0bea766c1190396065c0be4ecb81da010c25f80989d1f1a247474ec982fa060409385869d7b042475e8dda9d8f07341e481fc9d8b170c3854ec3890201f2190c47502860c846de4ec183aa050272ec10d05f518562f38e5c8c1f183c30a86d09d7f14bc2c64ebd9b720aac75a432b8dca1c4a190c32106563aee1fd83f90da13ae66dc81a305563ae20b1c0850592058a3c6c08505920d4c3c64dc19b8208e275cc2a90b8a3ad40fc4eb785ae0f0c7594eb587b20f443854ddf839a050211dcddf04753ace08682fe9047208c758c02d02613abe1e6870a9d5b0c4c0a24eab8d1619ba754c6a30e253a9e2ec85f69d4b075416b83c3064a0ec239bc5910e6d3a8e16c82f69c97019c7254ea181ba07d274fc10d0a453a761e482d71bf53a6e08485229d3315e40b44e97872a038a74ac5df0cdd3a4e1f484309cc707540338e629d230fa43954e8f8bb219ba6efcddf086d3a3625f80969d1711fc03d4e89885600c41174dbd89fa35c2157c0fd1b790ab615782ad0e150f1e1e3870a9d0f0fbc6b84e85806210aa735c68b1cd53a0e11c87810f7e102a740c5530275084610882289ceb39d41d84e7f804608a273ec59b1c6939ee1a883b09cf3180422342319ad208c273bc74300e539d617287129ce7181c738c3e9086539be27e84469cdb1a3415942b58a0a038a158c2b50e120ac2735c229042619ba734c1d50289396608084d5015d391e34682b69c8b0c940a24e358e060fd63dd83b887e70fd41f986d09c63014415784d9015d357638e8d5c9c5f040c715c0491ac1389e423880b0b6d387608585209c3713046ecc7e1108d374608b81409b7b149c72c85229aab013c0d18d54867f378c3d34337866e1b2419f4d7b847a34866ef84328e5b021c396484f81023912426c0611b79212e0308dd08e63021c39848498582389a394c0630e5109a60428268908b03cc71a4843810e387241fc2cd1c6120f62788dd8906f01546bd482f80d6391a415c4e91c5520960408e2e90470154114407380ba01ca32bc6f90cad196637c86588cab1be432a46538df2194a2c0c6fb0b0117be36a85ee846f018411b409981020262135c08504d50596041816482d3020c0b4443580c610d2219c063086502560408094892b021c24a443180c610c221cc063087110de031843682cf020c0b3423b80c208ea11fc061047d08e60308238847b018411e413b80be04ea249c0870925125e0438496812f020404b48218a1a3482137c08504dd1266043849886af1bf41ab45858df616121adc6fd06b50d6637e835884db0214136407580ce01d23f6c8370fd9204641b8810901b2114421472f905e1cba3e8c83d1c351ef641e87d08f771ef43dd47a58f7a1e923c9c7bd0f251dde3de87769017203440547f9901a1fe23f7c80d0fdd1f8640687e08eeb20343ba4819905620623efc82b0fbd1b0e42786c29027213c40947af8f5e2092401c7af10051fa63d787e88f871ebc3e148019002208a3ffc8210ffd1de641087788e5720fc39547bf907e1efa3bec83f0ef91c0e4268702908f212c381484390861c0a416c8490e051cde42387028d8720b436140138e6e004a397c72f00251cae39580129ccf0d4c0e082c9071536ee0308dba9beb01a46fa45838df6160a6d5c6df1b55365e0468d969b2302346c84d93811a364a6c1c0551b050a7e046829e9a9701ac6a544ad811e12b2059c089016502be04480ae848b01a412244af811e12ba259c08f09650936034824c849301a4124424780d2091a125c06904950a1e046828684ff023413f4281811a0a02141c08d050534e60468d38850b0234142444180d611020a3c067028d01f6032807c815b022405640ab811202aa058c08901610506033814080f3019403c4d2d811634b20bfc08b02fd05f6045817c8307022c0c1444380d6110a222c06b0889359e1fb8d669ab7012c6ad41ff809a07fa732c71f0e15398e1728dee9cc31a3c3854e5f8bb6100272ec5e50065396e26a85228f2320ac3c84e5989ae171272bc3d70e161a3c1164d5581fa) (ReplayFast.packedGroup 6 0x1945798b1902922b625ebc37f1e912ca60ba81ac8fd71fac6ca48d7829e05545eb48b39b1601ac033857320060d0c459886911ae2ca4431845d18892ca6033806510c62bba46bc5731fd922ce6c5857320060d0c36e80db0192149c035806900ca00540118b29045e3fd44598b6f1672181c32488d6916701a403380711166235c11a8c2d04c2053c65c83d318e5400e36e90032012401c035806900ca078c46a80711fda2dbc8028b38a00f036c06488c700e2149c035806900ca2dbc8038b38a013035c06481fd01b6149c63950078c0e190c4668ff511954016303864311fa3fd447d500381ae03240fe806b00ca21bc434886703c63fb458a845d190d4006583825716113ffe06c80c905fd31b612c826118d93ff614c82f69ff70e5c7fcc37507c132760348067074e0c1c1a04c7380d2019458a825918e52ca603480651ff2327412c8b289ff301a4032825304be2ce26c5c6dd1b15218e436813910c53fde12a825119453fd603580691fe7175c3114ff1802a008c1174fef8b6e1fae3f588049fdb036c06485269fd71b741e18d8a9fd335847f3c01b04893f9633286670c390e2e0dd838a9fc70b0442647298e5208e27f0c28705020c1c7efc37706d93f760e881409fb70b3c11c4fd98a2239dc3f34fb9808e3ee2745c04d1d153f5e28284409fab037c06781fc9fa71a842ef861c9fa30fc42564fcf822606340b24fcd8dca1c527e5cdad04893f260558fc786f21c2a7e2c57f02d10e3e0e482d1071d3f0e0df811502753f061ff86d09f7f006c0984fbd8192031c1f8805700653eee163823e9f7303ec03c4fb7885201542fe4fb3833e3cfa7d6c1f30a3617327a6c5030cc20ffc2574f4b83d2173274ac82d1032194a737c8190fed39ae1ba8f4a9c87019c7214dfd80d2091c01480e29bb31b8c3894d758e4e35d26e0c4891cde12326a3c04900f5336e2b98da499431b941ce8faa993712942704c958bae17da632c12d0365317e2cb8dd91041305634c85d50ca52eae1bf869301520ada591c0530165242e047808d1d2922ee5978cbd08a232fa45bccaf19821944664486b912e21ac45b88591176236e485863510f922de43588b71177191c3188876916f21ac45b86dd10f922de31a86dd121521ae3718291116e18ec323864510e622d443548b7912e2164148887d0c7e192448388db116b1a4444fc5d71bf9222e36f88598e4a1bca148c29110b22c8c462487f9b8201ca148c2911162216644b87250dba1bca2dccf650b710a4644b887f1116325414888591d7e22dc0af808f0112005c046808b18ca2eac1338093051e22ec45a8e6b18bd0a467d6889710fe222c64a885505223afc44f42918da6034c044808d0052022c2ca815f060a1bf46328bab182a0a4438187a506b20c5c1228c60992b227445148998e423982445c87f11163afc2d686d30dfa227c2c88c9b01aa031c04780890ce61a1c64a8898993720344198d46992b138426f84190a4d316e044808d056e0ac43488f02982715bc2a04b238c8e2192470c089011606c244ec37d0112022c44e48ad97c6062c5c448a590c208844524897912e0d2a44ec1f1035d2266047808d0cf61a1447048979f5a034c063808f002e023401487251ac2091444b837d1f6a0f4c1e281f11116223c4308b23045221fc44e8221114a3a3c45682670e16228c06a80c7011a1a3c44c85250a1a0bac66d489d811a2272591c3d306fa02347a6801700523ecc348822e913b316c44e835319362c8c12a8ca4913b328461283171929225e0698029048a3eb442a888b002e031c6b087251d7e223c430889f02be225c09c889c912f022c6098adb046a01c44558dab112d0c6e36d831a9d7f023c0458ebe9f6b022404581ae98b70224046808b1752316c1468c5c9f670df4044808d01160ac41e981ae9f631a446bb4faf8c7e21f27d6c0d1004e051a7d5c7210e2d3ea633d826706b619547d3c8190f453e9640c86549f47034c06382fe9dc713bc7714f03802e00a411748e59e061952470c8e51d1e23827d0c6fd10193e7e3d0879c9f3b149c26f4f9b85ce1ad27ccc0d3018e0bea5e0c18d17813e5e39a84309f2b0b6c10a82469f270b547c6421d80a602ba10dc21b043a1b427c8c707061a3e3e368821d06e13e3610682469e633cc41bf80ac9f17032c2924f89821a14927c3c1091f0b0f4c17b4f83859a07243e445b18b6216d45bf4f81809e3dfa2d7c5af0b513dfe07f829b015d3df60e9836702f93dee0848f79839e038a7bbc4cd0e153dd62c48d4c9ee714142224f7185a60a647b7c20f04fd339e1e983c519cd3d8e7b180e301160dc27b6c4bb09722e526f9c6d31be634a26a4c2ed1a913dae5ce815317053da6338868b09591bd61a286f49ecf042c07e8b9a9c7f13a422b8e3f086d3bc62bf849282c31864126400789e6194416580ed0976025c3a3878b0f7a125424b800700223bc40b0826e9ecb202c4234f63811a0b740714f618d1619aa7afc111022a2e12395c72b0e813d7602c80329c0308141478e009eb71c7c3894f598dce1b427abc2bf040a0a2c1354f5589ee180c2194f5383a2047c0a34f358a023cd27a8c1d306ce0b741d84f4f86ce364a180c2ab01fe02ba17cc301019a0be27a6c2b3055a0ada7a5c391060e0daa7a4c0a903653d1e7a18f4592ba18fc5084f438c8e))) (q (q (ReplayFast.packedGroup 6 0x2fe438581a9a06e06a256cc06500d6117c5b785bf037a1124074804318122b643854c0981b60364064806b00ca016c0118523096e1a4c34584c905022db45a184f1058e213c14682fb16992ff615788d511d2082c2b888eb179d2fe606d80c909ae148a5eac45520612f3e0338065089e2ba256ccad920712d2e47488d500d601a40328b35089e2cca474c46511d12b662b8902c95a741147624ac985260262563c5c11fd923a622e88d500d623a4484c46b1a0d23a622480db0192149c03588d508ba0abc0338c410b82053c63f48d5855e082c474890908ba0194224853f01b603240338ac72026154c56a85210ae22352484c2af0a7e2422562c06700ca06f40e38adc9213082c4748ac512122b6422e8553038e16b427a806900ca016c56a8ac9098e181c569883d0b531f2c3ff85a895b3019c032845d158d242656288e9089211744844ad787aa3aba484c06501b603244844ac588aa23a603588e9158a301c035806508d62b42567c19b03e92b1629f82ae957f099c69248e9855e1b0c29f806b00ca17040338ad117aa053c5f548c98b1615fc4744883900616a2231c6d70dd50abe157846300d601946be446388ba01ac56c42af9106117444186c3089201ac03482af19a22fe42318ad71896332a157c88300d6019c15783cd88da311a157c3cd11061b0c224806b055e2ff46748ad718950abe10581c711061b0c22480db01b20324035805b00460b040a9814f1812322456b85c51a2e34241578c0b0a463b445e78d110d1613c41408ceb051a337a441c44900d6019c0328acf11062d645738b5f089a2d5c68b86c3207e008400a90430b89220e3618acf079a082c22480db01b20324035806700ca00540118ad7157e2d4c5b88af10aa6148c73287050d261a2c26b85cb1192220c1408cf515892afe1058acf079a2b5c22480db01b20324035806700ca00540118523157e2d34575854b191e1c2c2e586930d16135c44188c9050233d45604abf8192112406d852315ae01942a4844d18962d2c55f8c8f8e4e323a55fc06501b20054011870b0b961a4c34584d7110623241408abf19eb395c81a4c4b9a2e399256bc707208a172a567c3cd04161124035806700ca2b2c5688acd158e2b5c2a9844d159e345c6258c8fa01221b2625c0db0192149c2d8c7270e160f3c2e543cd8b62323c62583cd1ffd323e38387090892036c06c80c90a4e172c75a8eb28b63112406d80c900d6019c03285b11896323c5ac8ae716be11345ab85271a2e171481f4c8f9896112406d80c900d6019c2938c8f19f6054c61b4c8f98961124033845108b633dc68b85c519e9312e03590411896116c22b8d02989733ec2348cf896fb01ac032845d1af916c610585b107aa3ffa475c55311ab191447945b18892342c2e584491fda16c446a856300ce019458b8b7d15e216cc2a988ea91ab019c22b845b191e053c62545b188923fb403585b10ac6235468a45b180d6019c0328b1116e216c4575854b11d5342e38580db01b2035c06483d303fa171c74d869305f91896103884c841740cc22e820a8ac30b1c700420b841615843128d0b2065346e1638dce9a2f036c06490229a171c7c22480db019201ac68d846308d2342c68b85cb20564116010801520870694098504180d601945ac8b5f08a62d72819c625206540fe0a88b0aa07b0ddc0be41a9819200540d4503b87622d8a7f1c24f1fc540e60108015026140de010801506fe04c281ac28d05262c72464c8c905da220a819c06b00ca2e0422c8b72a0571c2c811c4d30a451896105806b00ca18945b9844f0a7e2daa64ec6e51939189623286249817036c06484c90a451896105806b08ba14fc6854561a056158422e844901b6032403580650a4e35f22b0d02b00d6346c31288b3120215844754ad988d611b468a420b80d6082c60546c388923fb2105c45d00ca2b62104c20b04121b0a484c52715a918962d688b320461892325c9090c9621d2818c44f16d11896459850f0c4a112406d80c900ca149c2bb8b7ca05f175c2fc502d86fa0d3a815c449116615da312c6250a1e112406d80c900d6117423684652056149c68a502b81b60324035853f0a4e341a312c45d0a1e112406d80c900d640aa310c6250d8a1882815c527180d40a606b80c903f933d661e814f18f92eee2288cf4835306a40554baf975e31540c68bba975f063c0c48baea04f01ac0339025983a052c5f550238ace156c47950218d2602a4271501fa03e2acc0c68af4a03f063c0c48ab0a03b33cc5ac501b80d6019422a8b58a02701ac032845515a122ce80388b30ae62252770c01100063b82459d01311654066035806700ca11545754b2986f22ca280bc7bf0e813d2603380651e9133ce22b846119e53b967728096a02b1b841a1885890c711ac324806500d6019c4318aeaa02701ac032845508d62dca808cf33045d403e1a28d5ca00f1b7480348d580d6019c22b8c47029e3222469c2ef0779101e1f484068ac7158c475856911a5158e2af856311a9403636f86f0a01701ac033806517022bcc2a68b72a0130bbc46448b38dba22cc803c71d0de140165af815115cd3d265f38f49159a019c032900382922b9a7a4c06717ce01945854be797ce053c0aa8bd297cf2f9c0a58c1a827708fc3b1813a99732bbc0a48ad498e7052c61d4c2d80ce) (ReplayFast.packedGroup 6 0x1c7c38b48d591aa2f0462c491b8c7a246a562c63d0c66191452f4ab38dce175c30e4a4d949a2abe318864712e529364ba86351499292e08282fe948f0dc414c8d889247246c525864712e1246e32486451321243e314863d0c762932477ca4b0c62291a475c0fb1db123a6107822c90db1b441f9885b8bc600ca429c3eb0972124a3b3c37506e11b0e10a8d908c970be416982b88b7f073407e8dda88cf011422f85ed0811116e19583b0879b1a2c2f284a30cd10aa6487891b0442248a0d4c6210c3a0cd40a341a185aa091a0cdc1f71aea07d209bc07d00f6033c088c01d1ae103a63058fda807f00fc0cd811108ba019c032845915e100fe088845d00ca066c033803f02221b0c22a8aee807f044422e82a90b82019c032819b022206a42248add15e62b141e6890901d2216c01f8aae81d313d40338065019200544298f3103422ba425b84cb15b60fa45768113031215fc2498dc502c900fe033806503360aa408883cd121217045798ac515ba06a406b8021007e03a42278ae9026e0a241bf83771dba05f43a3853915b61d9c7ba8fcf0afe2bb209bc0650336019c0348ae10222181c27a845b01b203241578adf162e04dc57243cd8892345c5e742a983360f34033806520322bba0cdc3cd0336119c0d4811102920aa2284c19901590aa6224806517aa2b1c474419b960a119c22d8111035204ac034806516aa052c436819b05522c1c30388ef0aa630b2154c44900d201945638b390c0e192a0cdc14b089221b403282a90336345c4758b7e8553036c06480650b7e2b64569419b8892009400a819b169610aa0cdc60100d601a437186230bbe11240a5870b10da14e4095806900ca016c0cd8b07162a214c2638ab3162630b415484ef107a071c58487cf1681066e06d80d70192009456383cf03ea14240cd84df11db162425a45bf8b7e170c58a486d8dda11242b888b30aa62d8c476864310d92d8e06d80c900d201942118ff50a4223bc3038b3896ab05240d44b4b8dc63fd258bc2031fc52c1622a811095b30f5c8144ad38a4e2c52558cf650b790a7e1ae829e921316fc385485b8106020404280d901ae0194010802310b62ac455c836104fe0dfc0be485b8106021c0648065002a068479884cb16010aa606c80d7019201940108ad70e160bf41bf82a906ee05f480f864510b523a62278b0e91ab063c0c48bb088cf0f340d4814d08cd23261de85bd10161ee2233c1a908ce220e09585468b631b1c367834088cf044422481a90256116c0328149162e2df403280d70192119c68b8b791fda17145c085b10aa607d40cd88c91609116e0d480651106116c0a5814d16bd116e441811100ce0194573845b1879220e0d4812b1e920194088844900ce220c5738457158e31ca441c0650352052c0958f4908922b1c80d8b5c90a7036c0648e5a879b1174088438f898e148a088c38f035204440a583cc88cf368c6a643cd80d6019c1e6438f889206a4088838f158e052c035806708cd18e617683bc8ac71194484450981ae032481481f50b86069c385438f835204441c7812b204d119e2358c448343035c0648021002a068481e80aa871f04440aa81a8855f005473f413795ae0bda088c06b00ca06a40338b5915d604dc46a806b00ca0abc5b8806715d604442248467071e3fb45b7438fa0520194035806715d60f145b181c500d22cd41e98b4d05820c5c1c780f90a12374c41f808115fe0664560446780d601941578b7100ce2bac2b88111071e07c41a7438f80d201ac0328b3500ce2bac06b80c903ea07dc5b983d3078a17040e38b4d16c62dbc16080f9062e13ac4298dd2855f01940358067029a2baa09bc06500d6220c5b7813708ce2dc209bc06500d6220c5b785630352019c575811116b2112401280150272052409b8b110b862dcc2b888e90e160e3c349869108560aba1c7c4eb00d201ac0328b3501b20324569838f05820b345a68ce705f90e3e56c806900d6019459a80d900b6008c06287c90eda1eac3c18639168609fc14083510cbe19745b68b751f8a0e3c57f836716c52b6606c806b00ca008c042808716862db432f828095a70364064806b00ca03e47c28b4c8c73081c1638dbb0c7208fa474c3cf069d220e2b1806500d6019c57581a9110623560a48b1091070194035806715d617045b9854b16e1218e2fb884f8d9615122b1c06500d606a45ac806500d6019c575844901ae03242b18b710aee3fb45b78149162207f41a188628353112406d80c90352149c46a88e9055f01ac032820b97aa2d9422f8b6e835323a446a82af0416036406b806b00ce019402d8023169606a44418b5516ca2c445758ad10b822b4c0e38b6f15b213ac560804301da12fc6ac8b4d0582213c3588289051a2dd45a1865d05012d56032844f161e17045ea4b4181020b04075875c95b33af46dc82a31aa9220e0d488e911aa0abc035806516b22d5c585844b0b822d720d4cb4b0b5a23a446a82af041611240358065037a2b645668b5916ae13d42258b5d11062d0455e81a917f12d063a880db0192019402d8021010203a4021875d059a0b1c2918b55168212dc04b818703163df457d488380ca01ac5ac806715ce154c27a888295b32d2c47488d5055e082c035806517fa2d9456c8ad097f316fc5fc870a95b301ac032844908be2dbc2df8ad91582)) (q (ReplayFast.packedGroup 6 0x147c4ff89f713e2282c4df89e3092204e42858c4907fe41360a1812d0a89286653184b087ff14c429984b302863122012cf09004a0ffc83c8a1913de41341ff907720f941d64fd89c320ea14b46ca507d93de280c4d78ef89433280c4d78a18a0f705747ba5079a0d228342af89fca09b285450289f3209a27f2816c5d50d32195250cd02d141a286477c4a038df61be450150778db21b5c4dd5075940616744fd50738aee1502838c6450c66284a837c5690abe277a836c9ef13ba277c82689e0a0d7036414050698ad615944fb504f86f2413c1b681cf0359419e32290658c8e253a831c64513d1418632289e293df165c2c889eea0bf0db41b7808d20a54176045808d06dd416e2a190598d8e36227dac0c701a207f47da505786f2414c0198db182e2408a51bc3791f8a05c46d8456d8aca15b451b4db186f23f146d8816d028141561bc88e1036606b410e8171019200ca829c30d061e00ca5eac59717a93dd67ba8d88a0a30e5c1ef5035872e40d2827c1ad036203f40fe504d8a1a40ae24890429e771a3c2fb4f1d9e3a13821ffc379060e0e9c372836b1e760a041ff821a9e770e9c183836b05be1b026e7c2ed076d1bd638e86f494331b5c36c8a189b630c1c1d386e520560d026c4c721072e1c5a1ffc6cf0d963d941d387051b9e0daa012c3790d1e3cec2a28ef7004a13840ce8d88804b1a3c01283ff1be236c425a4f3b8d1e3cea825c50d0b2e389a824c423208f0fc42575045861a17743684b638ae62d8a821c59d1d7a348a7e0c5691f813e4633a8f90935f19d44d750418d8e14e43784ff587220c1c7fa4d898bee36242ff503f848240f6311861f207314146b84e5b8d1e396a81bc68f1f8d409e6b482289ad71b8418383791ad53f26347842319293f1618383a706d93eee18383a706d53e4634089b49ad70db41b5816d02e21b0c7fa4ad98dc621b23fac7f50fda36524d7c67f0d0226ba531c503149f1c747dd4a498c76191452449b186ea2b643908fc489371a0433e89b087ff151404780e1019e126c27d84e3009e3f240558707025a06746b58f910e1a3672012c4230a8a1a3c01286cd0bba0ffc81184b50232037c27d902702fd18b65308a4f0c5a298a81ac34b07bd40ce37390318bc61b4252ed03114ba165449d50318b22166449b502d93e2164c4ff502b8d860daa814c42509c5409e0478ef700660fc4271819d0a89408e1b8836d05ba0a02500ca010b22281a77cc6d31df1407e366836aa03714bc2a08da307e2015c21541918126064280cca0d0b322492490c921126a165c49d49218b361664529491f923e27c42cd8920923f165c2cc891ea02714bc804c05900aa15127ffc3070dc21b427fac14106813fb618383729fc709143114fdd8cf6211a7edc26306e13f6607e80aa9f9f154c5cf4ceb820a33aa7e2c397179d3c560bc83ab0b121b1c38b44278bfe17e42138f149f83078c5584d898d9a36227ddc6dd0e253e6e02880b29f0b0ff47e04f838d8e16227bec10101593dee29b817b0b113dd63648c729ed313ec2574f65874e3d2637287169e630fdc28084ae979f2f3c38b4e958df2174c33b8e949e4b131c27d85410a6214bc25a4f21819e12d22dcc59d0b713c7625a84fb09c53c6e0ee8ab09e3307744944f118c7618f45274ef7884a3c42773c37b1e813b7e2ac8f189dbb04640984ed98da61b545084d29870a34a2763c71d1aa9236601f88d8918f00fc4634ec58da622ba75ec7f31e35036e28c80e2804b009406d4eaf8e461c2a701ce030dd53a6e33b8ef681b7036c25a4e8d87fe12d2360c3a70d8139fe38f8dd89b0f1c8438946c18dca1c6a32cc6c10d721aec32c8e6f0b091b064208d870fe21b0272dc41b1929395e085852695b30e5c56c4e4d8bae38fa0cacf1d032938fe36f861c900b1fc44024e01803a08ba56cc72115b1376e06e81fc9b9f083c2fe4dc5883617f220ec41d09c534a60f78d289b43109c6cbc2270bf936460e580e29b0f1be47924d7d8cfa1c0a44ac03f1129357e16982fe9a731b5469c4d59842a0b6c1434ad98e321c5c3718ad89aab1b7438b4d398df219dc2e98f249a6b19f453049cb8dfa1be44e54d1783c22ac268ac0f31fb1058e0e081628f1b07043c64d11820601f2685c0611f0516be27585ae9a1303cc71f4d03838e3b7a67bc2c91dcd33d60848ec6959301045644ceb85aa3fa2674c1c31f89339e0768e8c99bf0b5c7bd4269859209a2421c4ef108520f6031883c90a7139c4294cd185b23562665c11f1fb9305633a8c14991f0414726416185c60582412c0e7104931ce1ba8d8698b31c8c6af4b4b8e422d2a625c6891e410a7e16e829e988f198c6cb4c458e3a3682605c2db1a712fe632f84d105462fe460580ae988312c4257852f07e21512605c01b003a0a0407084ae9813182c39446c18d8216125fec1750b152fe606680cf050200c42574bd58a1a16da5e7c6c906d52f0638c83e10d2e3e6a5d8c56f0b8d2e060f885cc96fb08341224b799a6a0a5a5b8c3070671195e37c865696c7150436386f096ab0e5c38a4b4b873a3f325a0c2d504952ce60168019045d2c1e1068248960b12b47474af38d9a188a578c5d90d1217e2577cf690cd52ba6367833c886b0fa421a4adf820202c256dc28b1ca52b6628182df0cca1aaa394cee10e512b4e1038fba958f) (ReplayFast.packedGroup 6 0x612776c02d1dd941b61f88032a0d70b7414350639d36269282cc65104d50ff61fe84ac9d830cf47608338a0af14bc839504f85c2091a822c16b035a073409450358942136a7fbc16f0b113fd60968171209d3fbe3738e590da1093e1278b211fee32622b6c56b0ad93e7619e8f8f82461b4274dc9cd04ce285274bc45508d62d6272cc3091d2d2d260298e58849f093c5a44e97861600ca6d8c03f10d1096e1718246849f096c1278b2e9b33349c019812d0a85365605484de969332d47fb8b4895b30c441f94a018dc2280208dc11b023a1b42515c3450de5285e36f862294030c2c19c49c3938632d412c8b488f1b081c3c649f98a6e16224e1c25704c22cba4dbc9db05de25724dac7110da10e4e1c98e96933f14d4257427989921c2a00fc02506f2007c393870b0d2a09e44e1899e84f300941bc87270e1607c42e784d30a821b3c1cb8278933f00942b880250e4e07c41bc903491c328ac09c8a1687eb1b3c77b817507e91bd628b871f0b8d18b634a8e64803f18ec00f45f18a62104c2a043f58d9e3afc4cf858c803f0fd401283790e3e1c2c34a88e104f21b3c2a185411dee104c269801f032e173a13cc0250e3e0de42f88d9506d618b413c82df0e2a1b1c2a08ef708261bd2316cf9d0c59238601283790e3e1c2c34a83f511c21b3c2a084d30b8d23861d583a9004a0de438f85f10c5a008c8118997032e150c2a386c7083223824cbc71f0b95238637888d88c5b1c7c32085c687eb00942b8856f11b20de438f870b0d2a0fd4364862d0e2d216e2e986528c5b216c3678f170d921c7c1bc83a907560d946cc862d1f1e06ba316c71f1bd2265c316871290b71b3c1bc88e110b5265e29f81a309b918b62818a0087eb00941fa85710ade2b1c371890e87eb00942b883790be21c7c38586950ade23644fc802506f217c42b7857111b21c7c385869507520e0c4db8db103ae276c1fa862d1dee151456c890e8c5b00941bc85f10ade15c446c8d950c823c2438f870b0ce61b1c29c89b50e26265c31643f587ea20724dbc0250ade0de42f8871f0e161a542b888d9136e0db40cb89f99b2a1c7c1bc89f90c8217324dbc0250ade14fc29d85711b2a0de42f8871f0e161a5446c8383075219044db86e30b9a075c0cb81a306e21374131848f0c5a3a6c40e87bb0772276a4dbc02506f217c46ca86410e3e26dc0cb85cc9fb7164c71a4f9d80460a024e9c1391879265e34b902b13a6265c7ed4f8f8e16135c2e64e6f8fa61f92391c6df0e4615d43784d9586f20eac0b6836c93f30ea41b582df0e3126d638f87130b9a1a9c0f449978e3e190426e81990b99190628d851501c5155e7378d30804b155c32080250c8e255a2aec55d13f1155e01286410aae284242dc9970a891fbe2f0885a8c8326d43f78640946f104c2a249b58fde155c50647ef8c7628dc4da85910aae1b5450a89a5138a27f47ce859d0a5a1fbc6ca49b58aae3c2450246858d0a19dc4da4df99bf214424fbc7bd0e8d190632089548aaf155c01289f7140d389606287ff0b4927de4dd89f69b630de40168db093ef27dc2ab8ff50c7a278a501c0a5036528060478e2493c30d146c549d58f6618e24e9c5d30ca926de7c79022893719d424d499f8942414a2abc9bb0aad265e77b841320a523267ac86b48aaf411438e8fc70ce627dc0128f090aae265c4f289a31402143c176856903c623224cbc557132e164431e89e0932f1b545019057133e266c4cb850f0ad2078c2de88090fda27fc4ce4557939e27544db850f0b2215a44e986db027216742968fef0aad415e176880d0f6627b282ac63d0c7e2502826c10303653e9641685d31f4941164fb8ff48b7316442dc502b8a063e1425a40db8a26036a807ce6f0ca50ad603582b49c37124470d44c1892213027fac573201d1fd6296859d0fea160a7eec2df05013f061718fca9f3b1be47ee452181be14827c4cf89021a038417e4f598d2e293a75ec2df0e421c626d7c12302851fae3f585b69ad71b8c38a4d1d891e36ba624c5911d7a16025b1c3831d8d28664e88a0b80a606c24ffc52d0b3a36524fdc32306d527de1d38d6a93eb0b8c12249ef8bae17ea4e1c379138527b60f183bc8b0b41ec2c249c39f8a05b40b889c293a306b40d880fd015d270e73586c30dca3fd24dec5d71eb1007e1bc836d06de007c18686f49373022404780c701aa3e7200fc08b003e417a450d05306d51bd683590568be3022c014902287ff16444de413f82820cda012c37907fe009420b84231e1212cc214841f0e3a1b744dd870b0be2401c8208fff0ab214fc82286d10dea4154187813f13711bd645188a120ad0ffe0128423083e3c2428f84170966270c2bb83ff0ace347437a8a1513e6124450249c3a0c2283237ad0630c8a41b22b3c50d0a1e27721ffc3ff0ace156c4fe43ff93d615744ef40259e12009451b871d16c640dc50c83ff137641bc4dc86f5209926ee36e8d88937327bc501851f135e26e428689ed1376280c4e1859d208616dc24888090fda41d237ac0250e3a40dc5b18a3714320ffc4f78a030a3e26bc36e86cf0a6641640a186f50a76413c0ae89b90a1a26ec4e889ed93ea27ec4e989df09222a9c7e049d1937a270e4ea89f713c126f62c1859d1d7926ee4e189bd205626ea4dcc9ed13ba26e44e8850f13ef04e453d8fc087ff)))) (q (q (ReplayFast.packedGroup 6 0x1804069808d0052022c12286230d9a15843b388968ac3034c0148245166a005c848808d1686094c2b08de51a3515860468b43040e022c57f80891582034c068828f0ac209a41a8903a90e742d4314863510e518be483862f10f92db62c58b6d11f142d643b80d3002e00a41238b3504a642461178b26884f1a3c21350478ae63cf2818c031005e0c42740c5d71d01213e211884f159140a63719030a01714d42c3500581420ddc34982b9057609cc086902900653e961bb8fa504e622827d2c03302f6417a7cec08d011e3a3a6cbc6910852365a797c5dd044a2b2278dc59910193bf624f84da941f18c450749a192aa281c11089a09dd307c42e5448b89aa3ba207dc10101f6122a761c26706b53a460e58f749d0b177c34f866a9d0322bc3134e7786720cf40ea8f9d0281390634f861c9c2b006c7424de78d1e108c2fb4dd58d2236ca6d5c34f1b3b1a7c5a54d7b8e3a36aa690c6910bf1344e08181f699fb108c2a04cd38d3e293a65bc4a517f92f1e371869f0c3d001e6678cd3196e001c5e34cd58e1206ba666c68f0bfd324e08c811d0b11322625084009907181c1668d7a981313dc6044c5387a6390261ac0e700e52fbe16f82868e7b34941c2873c97d71c8484e871697d31be42c8865897c3171c08585ca97732ee4666860319a92ee630386051a252eb65d6818d03122ee25d6cbad031e314a4c8c991172d2f7e00e807897bb2e745f0818b17dd26565ee818b17d126465f5818b17bd11365ca8b8b172e13dc10183e9089a34823bcc7990ef22644314899494bf088450847998c8e18ec318898e8ef318fc31a8a5e83cb07943bc879896a740140ad814f18792b96572815b029e30d2572cae502a22d4a63ac24b048e0ca46d64c71819a148a626c11b026130b63118fc10c39308e1be81ae96e7074c1b38ec896c315fc5b04b6d96e615fc5b64c218af205fa178ce1505e13076237843e982f032c06f852297b313ec8234acb80322f621acc30506b10e261c4909115952f66017842a95b300c40178ad897a305245c84795810a0afc145879492f7041c76148b3809608bc11486910bed192e37887050e0e192c17f48af842a0b6c122489196fa012c0668d60911b04146f3486f8a020fdc223485f9de610cc428c00d002221321c3c689070d20ee27c869c8fb312942c647b58b3a3cba3abc4ab0b0d18de2ca880c8b77016483645a18daa3e922cfc6fd1e3509b633a867f12f509ae1bc836f011a3f1c34586931b3903e60e5808b0216375204cc1cb02f9001e32882c509e612ec003828d000a000c24a826b0f1e1f62003c4bb051a194416280f909e6001c04c87470f161ef4136815f092d154602e875688cf36b41244463811a0224158885c87af12e423343cb89de0fb421843c187960f0438543b9838e3a021c4c155029e2f421c3c5d90cd5016e44d8387200e016a1c3c05b026b15cc44a405b80b60c4c09c8134841303c4039413580d2019c032834b10be2b9c12c8c2a80b7016c650888880b704d4104886f01ae03240fe85a100d6019c03288511112224464e81e3111a0f5c02d8c1d15ba0e2442483bc80b7078c1eb88510b3e168401f806b00ca016c2a98b1102960e245f583b9077a14fc1c3825501e231fc3e4803d1ced0f5e035806900ce305c2a98c70871322543da879f1a5e15cc457420990de157c06b80c91112328444881fd03c601ac0338c210aa6322209ac63710de035c06480670abe04d467e900b189a053c64981fd07ae0f1438b413590de157c4598ec501ae0324035806900ce019402d88af10a2222423186d7194232744188839107622440fe888d10161eec0f18bd90dfa380c1dc8c230b762c6463a8c8b0a7e0b0c07883890aa204d42748c831b8e082401e8e9097e3177c7804bd980ce30b477e8bf1029e2f6277ec14b02aa308a682c3130695317e33f8c5e99fb01ac0338c3f1a0a153467e4a178d8e3c5a47dc5971019229e0af85828c6f23ec37188a70c6e217a47dc6dd115d1cae395807290df23ec437490180d601a403386e721161b341a048fb91f6191c48048fd86ee3bf247dc8fd11f6175c0358069142d23ee31f88faa16715cc80348fd8c6a23f2780c68d1e0142c616f821b1fc142be30c825a99ef070467b50518e4241426f8c0a91da1216e33b885a97031c9c5c04da18d263682564c68f1be103ae0758ac899371a2c64d4d558e3a3552843c691210d384e1688e129a43182c69080e885e70bd417980e2a15b1c7c2e64d558dba1c4c1728d54a157012403c50a98ade172a853c6e30d521c52852ced70e31428e0858deea14307cc84e43bb85da0eea84fc49d0b0d42761d0839f01c541461ba905094af19d433f8a569807300c5af814b1879426e026807aa133022404784e0a12f022c047858ca12b1b1c3648128a127176c20b85f6a12305540a48ae4a11f185c368508d86fa07c40d9508b8dce188a7fad0531fe94226297853303093fd67fa8032a10f177411285f89bb703346ed508583960612841c1cf0355400e019817120bd25462cb895097cf2f9c58590031599420621184e2a0871644821507f882e14c42a2507d811602341b8507b8e0e06ca836c08f20d927e606380d305ed05ce0b989f8a0f30b4c16c866aa0ef099c1ab45218196148283ac0590bed370e06e8dc299cf010c673506f83a6) (q (ReplayFast.packedGroup 6 0x11cc2fd862f191e2bb65c68b89171e0ac41458aec95c7086410a8b8d043e033c0828b8f05620a2c57184730bf618bc576c25d12852b8e0188d7095c311e4561cd71019e01e2560c4f5173d2aee1e98b9095731ac45d04ab793222ad63598b8e93f303cc0394991972225a416c81031aad25a63568ba088a7040c21685070ab2114c241807c88a701346b141ff88ae114c2258aad173a07fc5ca4911837607140e08b8717062e141938ed2921b0c9c5c8490b915e241e1918b90920b01843ae884d0fb6004424c4903819e0b747fe4625810a1892467c4c717b121fe30288cf00030004005887e91ff1acc5cd48f9836a051247ac2531b0a2e22478c0070d5a1abc5cd8b8f05ae20ba0f2ce53076a06ec0f248e398fa2c2c0a98c1a917f0ddc45f48df91be0a3c1458ba691bf2e8c1468c2691bb237460684bd1735237625f84b91731236e1f48f5491ab378c13448cf859e09643a948c58a0a111a460c8c104b2094c59048c19932097c59748bf9af2074c1b548b998da4002456c97b08c5229645281e303ba2442452c96903b6244a44bc12502f9118e4528463112e22942318b1e9157041c85548a584ba097c1298b2c912f095c58d4893809a01e2447c10500f9218628685bc800f2184003473d85da1cf243ec68f10f9221e46a8bdc910302240458c2290fb108c84c48658ade3c9a430c64710c1215642a88df0b22237242ac5930b2e23d2399c6e9069d1bce2b78542800f001c45845638b3a389a2b0c4910cf2403c2c04007800e0354015844701aa00ac0038d7b1ae11316147828d17e90cfe1ba907c854b1b5474a41158d921b3430e40d38d02352203fc0930989005e22e8562800f001c06980c711620cfc08a801705fe316a00bc86110ca0cfc06380d305ee097c130805d011e022403f8017011a00a404582290ac2328c6548c5d194e2f0c64f8247064e0c8c27783ed08ba039c3008c27194a10cc0df82c90e690456430825f04c22194370833f01a6031c00b808d0052022c38386f3022a0a9417b82290ac2317464f832306a63292152c26101a2031c0448027002e022c1bf813103ea1ccc152889310aa076c5f28bb5031a3142399c0d1018e07d4399889290d722b45ed4733802e009c098825f0112022c42a81db04cb2ecc627818d17c50456384811510fa223a08ac25f04c2017406980c7011e022403f8017011a00a404582f70452158462e8ca71786327c6548247064e0c8c27783ed01ce00dc4858c271fda329446081bf022a220416482650e6521966c5833f0689158606980c7002e00a417b822908c50cfe80a833f10d5118e12c826104be325a19fc39710b90ade3488d74800f0adc2318865067e236c3708d8d0ac2405406a80d31f3a1aac00388778d1e225a003c02901a6091c06a80c70a4a001c43b88cf11fe238c177850d16a1001e00388871679225e4dc841b2131001e0468897011e2ee4044808b0c0a180c0038c62912f225c30286031961225e67086071965221e3038b7488c70adc231886490fb023404583071af1118e06980c705fe405446d42b790ca0cfc06980c70bae422c15b82ff202a22c215bc5611f3a023423182b7112e243443e88c5110e0bac1338b3e912f005c0148d8b200e0c7c11489bd0a7227ba15bc6e70bae02240468691056e17dc38388b11b161bc418f8539137921964328f99112e21ac1cb87ac912f3e8c432c56110c922165d7899090cb0cfc44288a510ca0e5c44b4865811202343488864912f005c0148229112e278444348a581a6034443583b0912f0224046887390e6225c55a828b1575225e146828f163d2216458833f01a600a436e88850bae3f8a442cc451f3a035406986aa90f3166468b433f8ac20cfa432c377056d1ff606980d105220ec23fdc6c915e518be5c485ed1729158606380171ac1118e046808b074e3fb219fc7fd08c61584455862f0c0e0c4c0698089002e0234014808b1b16091c1178b1b16562bdc55b8205051e1fec5988cf7067e09a23fdc3250ff62b823fec4630ac21ff4303890311e2181c45c80d1011e009c046814710ca04e45718aed09de0fb421987cd1b7e18fc68d48658c8621da3fec02701a2034c014824d0ffa051c57047fd81a600a412687fb9676022c57b81bf011e2cdc1f684ef0056005c2a9857f0b561ff43fd8de10fa610c42498449089e12dc2158b3290bb0234045836e88c7219423189068f5b023404587ac88c702340458d8b08c60d0c44b836f86ea0dba231cd8b0ece034c0638089002e0234014808b045e0bfc15883451fda118c58e8b3f114a097442e486590ca023c5ad808b15f6362c75f8b6111f121962b0890710ca0d0c1cb8896907b20f471e8ce890cb02344fc886501162be41a2860106260c9457181151a062d1a432c71d0ece034c063801700520bfc1a28f65045e118e044808d0562118c31f8905110a099c45f446390f2118c133886493f3401c069802913f2372c046808f168a022c580860101a6031c03f8b37058e081c5bd81c309ea213412b8e0b169d27e60478089158603440768bbd16ee0f146f449079f5e241a439cab9163a0a4c59f47678dc6177c720456190e615840458aff011e2db22b0cd8b0112034c0638017011a00a42b09015045e2c9c3b382ff05611d9e0448ac1011a2d0c14789f910ba09745a645618dbe) (ReplayFast.packedGroup 6 0xc5c42586011ee52fd60e781d5042e2e1a5f1ceeb17292f7e23a8bbc90ff0964167887e97bb086c1434bdb973e13d45cb84f1173210fe21f8bbc95c7053c5c34ab7850e12d41a88e98922f21bc5cc420181ea03c4099cb8704322ab201ac03501ba2adc5c840358266245c10080348ebf241c5c9420181962b8a099c133174208f45564133970603740998245215e0c4c5cb8035155a053c5c38b910396073c5c28f5f173e2e4c10083b8806b2e0c10c8035170e2e3c0a88b9d12f623fa099c0cb003635840998aad042f053c5c14133841a08545c682170266032c5c381cb039e2e141b98b9317220d4c629875e927f11ac07984eb0aa11d7e5c68b89171e0ac4145893e84031d7c3b28de30f9e2f6c100820d042a2e245c6826905120a2c7c38b8e97b7091c8578601172e13d422e8bb897b311e4088c11100f1245e06580dd1fd104ce0998b830196037448b8aad1ac2006c4868244922f04cc5c180dd1722245c1938b7c826703745ec831302662ab411e814f00e22e845c38917039608347c68f5f173e42bc3008b970772154c27a87650f9e10da5ecc0cb01ba091400d820d1ac2245c556413397b209040998035171e09745c4804b045e175c4598d4f11fd2f6606580dd15c6091a5e1c2fb171d245e12f8b8883b32e7406580dd177a2ab410c8b871ac2054400d8b83172207645c58327048907665ce8bbd155a08645c38151170607445c280830356032c6b0804b171201340da82cd040618bc1298bc3109a076448a89ef122d2f0e5de8aad0196358400e80df0c02181c2238b96977b2e747b5815b039a2e1a5a7c3f90a8908f65a78b87039a3dac11e8b90969f056c5c88b9d047b1e1406e823d17162d3c5c18ab7864e2ada3c2c4f709da13cc5cb8b9b173210fe23a8d66847b181412c82cf036a08f45c181cd170e03bc43f844908ba11942358b97172a10fc5cd423d859e06d40a78b870396073c5c28b9301060c5c11e884b0f0a03c43d58e13171d2d3e0a78b87169e2e425dcc553086d2d3e06580dd0d5e355c5c74af3801a2e3421c86011f29242e14c82fa8f7f0c4c12245a581e61542241cd611559102600384091726120c4858b8c89670854457890d0069102616182d10811120e15f82cb08132e3c5d0810d09fe38da01ac10505aa091c6b086e7170608645c381bb003a00d4025804d0c5e2e441918b9317722e545cd845f04322e1c07b805f020a01f42418479172e13a41f48af30f8e1f2c6f087bf0ffe2c7c2048b8d096e23747f284b3173e15e42d985530b49120e5cd8b4f09052ee610c8b8712f62d860a88b9c956f091401681428c970424725445389ce0fac24a42198c9608645cb8abb156e2e742298b9b1a9e2e447248d630c5e006c00c8e4f170615345b0824704b60b545d1cba717412d864f789808c972e4455d8b61020639245c4825d171e33ac62983290e35086655d810304322e44724807d171211e412e8b8f19d60f4c194864b069d086610c8ba2975f11dc5ef8d5084332aec2828219215d2e8e5d08ba3175e2ed627e8bb38d5a2e6a5d7cabb000e040c71b8ba78d5e2e3a5d1cabb16c2037406f8219048e186c38d4b7b862e36ec3c487cf0a9a10d255dcb8b02062aec5d086af171e361403e8d61171201341298ab7173a1ab42268b7588ee2e6a55dcb8b02062aec5c78b75172e01f423b88fe96eb095c55b8b9d08a62e6c6a78b9507d2116430382c1020635847248035171218bc1018e82956f25ec55b8b9a95770b640818abb05fd2d865c882e106463f9c6b14b4d8892119422083ef17291e2e16a8b8f05c604ee3578ba0801f0b545c782e31571002e0e2805f062e00243e48dd30f06003c11f40098012002c09d477d847e1d8c7e141bb837206ec30bcb8306622e4a111c0cf019603340638223155a041c5958ab51735088e102821f0c322e5c30080e5019e00ec22e825f00e63b8c39f874117321e2c30b877d171e0a2c7ab82230c9a18bc35983f11736131c2574617821a2e6c30b84e909da2e5c30c8ba08c2f04245c3810d17360394065803b0c0202145a68b971a122d8416482cb17262e84308861716ea3f3c5c14b758662051c5b6c1211f1d2d8602e814f0fa22e0c0db81bb170a2e4c1988f52969b04345cd803b08d627e4300873f1b922d345c58b4f8c3225a25a6c205058e094411c4b47829e2ab25a2cb9910de2e5a446c14f11192d0e2a9888c967f39145c84b3d97363d9c0838475170e2ab459dc15b17392cde2768b9a966b2e446e68b889667041c5cd810515692cc63268286965b352c5cd4b2b80ca04140714b1f810a0b243e44b1d85820b1c5c78e3b17192c6e7b38b0189d62e7a57fc3f71a952bee1f98f5c95f32e4457bc32717052bce2198f550c02181c5d08b8b04b62b8e00d8d6095c32e0c4c8cccb170924462258b95009a112403d477b8d622e3a2e4c215041a0ac45cd84e900c60a244c88b8701ee17241bd82b90e0a06cc3bd88d587862e42446c14717051dee10a8b8d010a085c100802d17260dac1ef8911059205f46e388d51709172610a820d111a0ac210cc029041a2e245718215003601e410c84730bf618bc5768e37172a011423b803115c22e341008af30512088c3bd878b0b92073c0e58b9304d22e122e4cb9b173a2e1c2da85c913152bce106821500362e2457180790432))) (q (q (ReplayFast.packedGroup 6 0xe0c0618b8b024202dc0878021004e00b40058ba106e6039409980e3173613f427d8b97173e2e64305857f0172207c3eb883b1086077e3268335171902e60998b9b173e13ec5cc857f01721db43ff81650b4e061c2d681df1ae62e1a1b9cba106e6047c5c28083016e07040618b8b00c211fc3ad88011b7e2e7c302838301862e2c090811f016e00b4005883b0c9a0cd45c68ead15a511fe27b84f316890dce37183830e350d760178021004e002c27284ed09ee12bc5cd8b9701b636f219ac2871fbe0a02061c90d01850bd6309861b0da10b1e24c835116610a66005814484a32e6c7b3810701772d1c5c340b784a22e8405d869f016e0af4016824684a302dc15e802d048a0b445c98907016d030e0168244817702dc15e802d048a02dc05d8ba105a21d7a05dc0b7057a043c01680bb09fe14142818b9b172e2e7c5cc80c3049a0c4c11182511706154c1dc8d6f0795094601680b7057a030c126811f02460cd41988b932162152a111c45712222ab2061c6a7017702dc15e8021004e00b400580e301760a1c5c682c91726091c1118b348177009c15e8021016e00bc00c802d20a602ec1238611211d02ee0178351016e0af4087802d024614dc0938b83096a2e145cc80bb0c0218645cb883d173d02f67ef86c306e502ee12683a71fc23fb205bc2bd005e0064010802700162e2c16782cd05820b1c5d08b93171e2e343e08b9b0176337c5958b87155a0a64829836706ba0bd45238b890d5600ec1288b9f0e2216cc05e8601018602dc368860f172e115c7718d15173212dc7a642f5973e2e2c1638b8d059e2e843328b990c9a0b345c9829906ce2e141a882c1171e002c01382bd01762cac556802119be2e1c3e08b9b0186043c2bf8ce90ee21f6c24c849707da3db45cb8eeb16750a665c582c1171e002c01382bd01762cac55682cd1726008466f8b8701c60b1c5c682cf174200b41438d9305ea0ec41858663017b048c10b40bb97160b3c5d08503173214145cb83ed173e00843e08b9b058e2e341608b8f059a2e4c06180bf017a02ec15e810f005a1a8c140828705320d441b38b89170a080c2bf8ce90ed61dc439788030076169c55685b308fd1f061678ba1001613fc58e46638e22198c368477d80162cfc7b545b5838e070c57045af82822e0a2d4c2cf0aa6182c3be454b85922e32234cb93038a2e0c0e08990887f002c0a0420984aa082221ac50500160b640038b2a87af0b940828e0a847b0b646f7423b9c9e2e420ecc2cb20b10446083807c806b002c15e82c516562e3a005c035155a002c2248435172e037c0658110806b002c11d8b9b086a2e5c06f846908c22f8c5ce400b84762e6c580823b173604cc1eb823d170e10fc55681d9172607545c1800b04762e6c0998435172e00d45c581b5019605445ce84790eb2223c5c48b17171d076621f8aad086a2e5c06f80cb17b20762005c23b173604cc21a8b97006a2e2c06f8087010602ec5cc8b8507ee07440e98b8317262e7c005854b1ae211e45ce443f847a2e1c21f8083170a074410b443f84762e6c09983d7006a2e2c0da8259087e1d4a11ec23b173604cc1eb8035171606d455d81cb039e2ab45c28b9301060b343a98255172208f45c78cd1174104ce07980f7026511fe10c8b8687af180421a8b9704762e6c2d48aad04322e1c2d7847308f22e545ce85b508fe10d45cb886f04762e6c01a8b8b00c206d406e8b9911ba0fac28887e70fca1f8c3e087d30fa20f5c24a82c705822e243268b8d171e083c14c82808b5f10d45cb80df088916a63008435172e00d45c581b501be16bc2d484411e6a0fbc5cc8b95010e00f412c85508b5f00d421f8b8a8b5318045de8435172e00d45c581b508e22e5412c803d0aa211fe0438916886b00d45c58435170607545c982cd04762e6c0e68b8701ee11fc556845709d220fc12c872888ff2f6c11d8b9b09d210d45c181d1170a020c0da8035171601840e68b8701ee07545c982cd018a1ffc3e48de1173e11f45ce85490b5d10d67e7843488fb112423f8e73172910d611d8b9b086a2e1c07b84e9006a2e2c03081b50196053c556847d1726074c5c28083107e16a43e48de1086e112403e45a9907e08ec5cd8435170e2e7c2d984e9006a2e2c0da82c1171e217c22485a9086d217e21a8b87029e223c556483f806a181c5c5447d84762e6c21a8b8709d203dc01a8b8b059a181c005443584762e6c274803517162aec0e581cf155a2e145cf8b9301e6154c41f423b806a2e2c11d8aad10be2e3c47a823b155a08645c3847d173a10d40a88b82886b217c5c7823b155a10d401a8b8b019607546c28b93171235841668203003a2fd411c447d90be2e3c11d8aad0902223a21ac7890f9e2f7c11d8aad006a2e2c224848108ee11f45ce8b97172a181c21a8549173d217e11d8aad04322e1c01a8b8b036a095c16080f517be112423b8b970c0e2b0442f4bf58c02181c6a88b9697bf08ec5568bdb819601f21c6ce23170d0c861d9838c847700d45c58bdb064203bc5c381cd17062e7c0e78b9304762e5c06f80cb1c322ef211dc31704b2181c22e85531906004411d432197b600d45c58259036a0c845cb860708ba217c21fc2cd17ea2e4a190c035171609645ed81b5087e2e640438bdf047a2ef45d08bf5172630345c19039005e0c845c84c0d859a) (ReplayFast.packedGroup 6 0xb5c16e8b8f171a080412a8624846f03a405c8313005a18646fa8ba2801f02e41898061170600b41638b93062e2e2c11b824508ee003c5cd42c7846e03a40108027001610f459980e305ca0b5c5d14237805e0064561416182c208dc5c9416182c22ab405c831300c22e0c017802d062e2e2c122800f165908de0b08aad09ca00bc010802700162ccc07182e51742352c59b416189ca02e4189806117060084013802d00163dac0a78785170e2e840b08b8b062e2e4c1728b1b01c503a6017844701720c4c0308b83005e00b407084e509fa14141268b9f17362e845c581c70266110c5c1844901d221fc55640b9817213f45cd82098a0a25a205cc02f017235c2001c2550412000c11b40b980c22e0c0748aad1ed611d45cd8b0101722ad214cc2590002212a074c21908f22d845c340b980c22e0c02f80b7005e03a416a82d705a62e2c5c98b8d038a021405c87c902662e6c6b8847508ee3dac55641df8ec62b4a074c06117060084013800b0177038c59581090175030e01687be81731e0c73c8ad280f30c4c124406f8ede1e1c3c7876b0f06081c18b8269046e0ba47334061805e01bc5d080e90a9601e40378ba105c62e2c03082df171a006406682d9171e02e46dd8313053102e612a848280c301e40378ba105c62e2c030811f170a0b945c982df171a0d4c10382d9171e080405c80e1010602dc087802f0f021e0c6f187690f9209bc0b484ef0c9a030a074c07900de2e841718b8b05be2e3410382d9171e08041728b9301c2047c5c28123024202dc300860f172e095c39783e3047101be03c86af171e0b4c16a8b8d1716077c3c0806f0c02346c47a8259155901be0ef878100f21abc5c782d51716018408f8b8505a62e3410380b9010602dc23f8dc7058e2e5c07488f500de2ab2163c07901c200bc22341df823e2e1403c86af171e0b5c5c982d3171a0d4c16a8b8b040e02e407080b7021e00bc6f1876904de05a43268651018715e425a8b988173047c2768b8480f3009c010800b00f2038c05c8b871ece077c5d0864b0ef502e619a8b9903be2e8406180b908fe0d740dbc5df178d02e608f8b85036e02e419a8b9903be2e8416380270042002c03c80e301ca030c5c58061010602dc087802f005a03143ad876d1002189434e8b8d0c9a2ada05cc0b9172e0cd40ffcb990c0221ba05cc1df17420b1c0138021001601e407180e501722e4c0618b8b023e2e1405b860b09ee07fa19ac1df17420b1c0138021001601e407180e501722e4c0618b8b023e2e1405b84f306aa2e5c30581ff83fe2e1c0db833483ff039410c8f6703fe3024556435583be2e8400580b911e22e4a19ac08310960c4c73441df858e009c010800b00f2038c07280b91726030c5c58061023e2e140418123024202dc087802f005a1c443688b9f0386077c5cc84f10afe03143ae876d0fb633a41a88335050e2e3431286010d550cd632685df0cc50b1e01380790186186c5c541df8cc223b203cc0b91726030c5c5811f0242033c0ef8079058e095c5c78b911d4a0f0c6bc82f6858f030c5c581df00f22e3405c8b93023e2e140918335172e14042828b9f0b1e2e645d081c30afe19441638988866b125c5cd80c31716077c03c8b8d040e1394030811f170a020c05b810f14d229ac19a8ba10a062e7c5cc81c30afe088c1f680c50f921d74426876d1bc21f6c304860d19d205941e5849909260d542a7864f1a790cd6272811f170a02dc19a44ed83862e7a24bc1df00f22e3427280cf01722e4c0618b8b023e2e1405b802709fa398c5cb8ba1066b2e7c30581c30c49077e05c8b9301862e2c08f812302660dcc5cd84fb0b1e077c5c28133173613ec5cc8b9f0afe13f45d08621171604cc5cd84fd172e182c4c341df84ae2e3c75b8b9080f302e45c9807917220c9447c407989ca033c05c8b9301862e2c030811f170a020c05b8019018a1d6c3e4875d0eda36fc6f087db03be2e8419a850109f62e5c5cd860b00f200440748257171e235417f407989ca033c219882b00f10cd608f8b85010602dc27280c317160184062876d0eba1f6c0ef80b91726043c0168b99058e0a1c1a88ce9173d01e6556844900f10b1e5cc84e5010602dc030875d0fb6193462582c70afe2e7a163c4e5005e006424c849707da0fac25b8b97172a10ac23984710efa2ab20efc4e5021e00b42828503172e2e7c5cc857f19d20fb416340b981862e2c030811f170a020c09080b7021e00b41c181c101720dcc276876d066a139428285030eba2e5c5cf8b990fb615fc67483ed06a6077c24c433589da1db405c8373023e2e140e0838301862e2c0418123024202dc013802d0b4e18043078b970c361cbc5c683350c9a19945cf8b9909ea15fc482472f838202dc087802f040e0d4c3128d1b02d213bc3c085791732378c25a864d04dd186e005825704b22e3c5958aac8b4f02e41b9811f170a020c05b81c101862e2c030802f0242048c2d3875d0fb613b43b68383021e00b45cf861b173215fc6748353171a0cd4326866389320fb42a5461b970a23b4030864d0cca1e345c645a7973e13d42a5c8c5172d13b60178121024602e408f8b850382020c05b80c3171601841b980c5004e008400584e501c62e7c27584f5172e183c59e8fd686e70084013800b01ca04cc07184ff173502e608f8b850382)) (q (ReplayFast.packedGroup 6 0x353c5ca844f07d210cc3e7810700c608645c38f95171a0b2c0b481bb0eba08045c782d51f26091c0a8908705f505a67ca8b8d16822c1c5c782b117120974145894482c300d45cb84f70d5a2e6c6a78b95089e0fa42198de100c61a5c0038219170e0194004800b0c420584025820d0066178430e81a90dce2e0c41488af1b6e06e45c78b8d1726080458f41618d2e00d431086ad1736353c4f7815109662e9a0a8c6ad1736353c3178b89006a2e5c27b8b95089e0fa421987c71bc6041c003800b171a2bb41028e3705aa13ec5cc82fb0512076201acbb5000e0194004803502a22e3c12b825d17162e24025820d00660fbc1fd88b282a300d4003800b020a38dc47a8b8a806b001c005803517161abc5c781051c6d00d65d38b9f04322e1c0de84f9000e00d4032800b020a38e45c68d1b0c4a1e2409987af173620ec3288aff1731049e28182d91655030e274844b1ce102ee0e381c90c2d01e61048079001637f205bc00b1c6e01e65a08109170e2e44193821680070b04004800b0e861e0c0018f6b0626051a038c5d90bf901be1908b9280c32ab4008805f801210fa008c0ef170e08045c781331736002c5c883d31bd23daa007c45d1ea90036086823c8013003c5cb8ac1173e00b40048b8b00be0b843df80091716017c17080611706071c0078b970aa600445c28127024a02dc087802d07721d943e7806f1ba60214043800d171a2e6421c83670c023564126866706661b42037c02d00e1017e0048b8b005a01bc02f8201171e0b54038c0c30c02091a02fcb9300e2003c5cb810f00c22e0c03783b90eca1f3c3b080091716071c2a98011170a049402f80b7005a374c58f800d171a10e416d8601049a1b9419d4071801e2e5c0878061170601bc1dc87650f9e1d840048b8b038e154c02f80b700e2374c58f8af280e300445c2812704022e3c16a8c750c02030a037c00917160c4c016878b048900260308b8300120c5c05d8b92801301bc5c7800f172e01c45d0860b00f201845c181c70aa602dc08780c30012374a05dc06f171e01c41898b910786293c1a64079801e2e5c0308b83021e0b4c16b8b8d17260c5c0ef83b880e301bc5c780611706071c0078b970aa600445c280b7021e002c16c837300e2374c03c8313062e2e1c5c983c902120ec40b881f480e300445c2802f005a02140438b8d00e22e6203cc06f171e0b641b980611706071c0078b970aa602dc0878dd3029e2f4418b8aad07ae2e4a037c0611706071c0078b9700be02dc00c820100f22ab410c8b8700de2e8405d875d02a21f3c5ce847d00f502ee0168085010e2e345cc80bb018b19945f7406f840201845c181c7001e2e5c2a980b70c16095c03740bb80222e140078b9700c22e0c087835106ce2e4c18b83b90f520e2a03cc20100c22e0c0e3800f172e154c05b82550c0e01ba038c5030cca0a1c0bd84b480df3bcc4288438802301bc0088ba100c22e0c010802700160b641b980bb00222e840308b83037e020c0078b9700be02dc272850309fe1d745cc8b9f17361f3c038406f80222e840308b83037e020c0078b9700be02dc5c78201046e1d743e7806f0a0613fc5cc8b9f173601c61f68553044610c2037cb8f040201845c181bf016e020c02f82370eba200c6e38de300f22e2c0388b91062e2e4c189806f173e03145c680791716081c0078b9700c22e0c2a98011174206fc05b802f00161c3c2d585790afe2e6425a864d0cb609bc1a883b1077e1c2a062c00f172e01845c1801117422e3c5cf8553040206fc05b808300be08dc3ae8803005e16ac2bc857f1732199425a4071801e2e5c5608b8f04020582037c20100222e8403c8b8b00c22e0c0df800f172e02dc087802f01c20b9416f8b93171a0c5c1a9806f02c205a4277857917321a9425a4011974e00440078b9700f22e2c0308b8305a60b5c5c68b93040e0c5c2d48b9e8023003c5cb80791716182c0308b83021e0084013800b018a004407281330402030c0718b9b171e0c5c27d8b9317222e7c5cc83c31cf620f2008cba700c22e0c03c8b8b00222e4418b8b93001e2e5c27b81bf016e020c02f875d0f9e1d6c4008dc70ed20314305810f005e002c1e183b106a21a740b4864d0af2292c55682ff1d66033c5cd84b51c522e62008c00f172e13dc0308b83037e02dc041805f0eba1f3c3ad8dbf00f22e2c305884b047e095c0088203171e10cc5c4844900e2356c55640c5801e2e5c27b80791716182c0308b83037e020c05b810f06260314061c00f172e01845c1810f0042009c00580e50266038c5cd84fb173e340c5cc4079805a030c03c820103422e3a03cc0c3046e00b403c8160846f003c5608b9682c3003c5cb80611706020c0df810f016e03167e78dd2818705740078b9700c22e0c01080270016058417180c309ca13a412880e281870184007815d02c20b8c1b98b83037e020c5cb805f016e043c0628d6d01860ee45cf4161a12a045430e86cb025104ee27e8b9a81d3049409382f4801f01845c1800f0173071c5cf400f846e2e2c0078aad04b200bc0138061170602e418b8b93016e03a43008161001e2ab4163831300162e4409d8b8f078620bc5cd81330c4a2e347a88b85010621343a9820308922e244818d708277003c556816101d2180405b802f0402095409d85051ae211240008752858f) (ReplayFast.packedGroup 6 0x19547d3835684331a3477342178bee3a9c2ed8f1c841304640bf4207809e3df2056c0fd009e02b2101c2030c5218cc4b8420392e618f44c74009958a0022100c03104fe0a1416f83cc83ff236c27b873483bf00b400c822c837f012c03d41bb8d1a09dc1bb82b8837319dc2d041a9884a15120cac1db1cf905a6017801d0261059628b84e282a330ec600814b16b905360e58d12828f300c0a38bd302b22b9a0a3c153029a2b3209dc25b0cd504ce665833a824f29b4537819481872d4c47140c18cea40b205dc54308f6151205cc68d04ee19ba05bc0330bce09f4046c4a51d55021e3458693004901e626d84e100e70404055406f8d263652030c6cd0d8a0ce202fc4eb03921f4201ac2e51ef100461be83e0800b13ac07684bb0afe05943b8876d0fb61d342498005012d002e0e990828013243c4774003893e1a2c677400180be2e0c0008035155a000c5c7810915c5000e02f8b83000200d455686b31ece2b8a000c00100be02e45c1400180c22e6c039806f172e00240088b8b058200d455682550402000c5ca803d08c21544000808703fd000e03c8b8d011a01cc0378b9700d600240088b8b058200d455682550402017400583ef00061f240438b990a02038c16f8ba1016e180400084491acd02de0088b8b0c0a22a2001c06f172e000c6b88061173601bc5cb80090a0a2ae203cc061173601cc0378b97001200445c582c1006a2ab412a820100ba021431287c90c021d0c03c8b9507de000c7eb8ab8800700d4556800900222e2c12a806117361d0c03c8b9500de2e5c2248471000501e601e846113f10186039806f172e01ac004801117160b0401a8aad04aa080402e800b09fa018400380e305be2e3404280790f9218943a186011db6354c5ca407980c201bc5cb806b09fa002c00380e305ca11a2039c035155a017c7b5805f170613940378b97006a2ab45cf84eb173611d40a7838c80df01cc060806e80e700d45568009040200445c582c104aa181c0d4406f801200445c582c1006a2ab412a820100de180456081a880df00240088b8b006a2ab430388a910922e7a008c01105c601865d086af00110046034800b00222e6c6eb8b9900de01845cb406f80222e6c034800b09fa01ba030c061173d01be00380e280c300445cd8069001200d4556800b000e038c27f8ba10c060b142da8730802300241738ab4801300245c7400f88ae27e2004c035155a00240058007001e18040938011171602dc7c981df171200ec0308b970c0611745d080730a061cfc5cc8b9f0f8a0f2c5c8855315ee2d0a030c2d5006a2ab403c813a8023003c003800b0c0a181c5d08b9705b20ad2007c035155a003c0348b8b04b221d45c8800f002203647054011806a2ab40348b8b04b201ac5cb8067002200240058b9312020b347b581a909d222345c88b9b170e0f4c6f4400f806a2ab40a8800f04b2097c5c58b89172220a41948dcd0e35003e0a88ba1000e00d4556800b001e2e2c16781691c72038c5c6806105ae021468d8b930f0601bc02f8b831ed6071418b8785053101be01a8aad08da2e743c28d0b173d003e0dd81511742001c01a8aad0012002c71b84e503722e5c08a80c3173613ec2048b99173e003c4148b89037e051c008400f806a2ab41f6800f0f961eac043845d05aa0c4c05d831901de00445c3833100de37ea061c035155a11740038009026606fc5c48829041a1b9c57d8b95018600f43e7874513f106e616a8007001606e20ddc007006a2ab400581bb171602dc16a8f931712077c0df8b97105e01e45cd41df806a2ab400480ef002208ec5c341d99b5a091a0dfc035155a117401d84e50012002c039873f0f8a2e7c21b8bb915f22d0a0ddc151174200d4556800b059e05a471c8b8d00c2346c6e4873f03762e5c27b81a8837700d45568b4d006a2ab4039803d00be2e547b583ef08e211020b4c2cf000e00d4556800b01c213940b481a9172e06e64178bb2835311743944169806a01820a8c007006a2ab4005800d05b22e6c071813309ca14142818b9717322e7c71480870f9a37846df86a7024e3b8c01d8b891f262e2c6858d1b17262e343518f71053e0d9c1b18a46824f00d4556825904be2e2c7c98b88806b05a43008b33006a049c5c74035966605a43008151172e00d45d0800700ca002400586b3173613fc6a780e3172a0b8c16f82e5089e2e2c5c68b9312f6095c0d44169966605445cb81691716181c01a8ba1000e0194004800b024e2e3c3598257173613fc6a780e3172a0b7c172844f171a2e4c4bd81a9973a2dec2d7412782a22e5c01a8ba1000e08645c38065001600340938b9b173204cc274845507da2e7c21985b31bc21f9c2888f6d034301346b0416982a22e5c01a8ba1000e019400582e304b62ccc07184ff173617243598bc282a300d45d08435171e054408388fe82a300d45d08435171e14140038219170e019400580e3057a0b8c16f82e517162e345c98257040e054430082390f061e5c56d8b890d662dd43ac4151806a2e8421a8b8f02a223fa01ac0350c02180c5cb8bb302a3041c5d74035806a1ab45cd8d4f12f62e740a88b8b02d22e24129844c82d31ab45cd8035172e13dc6a78b95089e0fa421987cd1b7e05445c581070d5e2e3c0b08b8d11ea346a0b0c2d3121505460b088a9006a2e5c27b86ad1736))))) (q (q (q (ReplayFast.packedGroup 6 0xf5e1eb8a428a93005475f833d1eb512265508f0b0aa6359c54f43e38d3e2fc217fc6fb05fe2904323896e85ff293c37d86f9147e1a7c51e863512dd0abe2b68568851f036439083970e320dd45e786f90df63bfc32e8a3f04d326c478541a58d3e376206cc6fd138d01ae346870a80cf15dc6d140658bbe1a7c33587051bb1016e84281b280831bec69f403f80820a3c10280950e9e09a2011c1091abd00865b68140802b0054803805b0ae2005601f806700ca008400a81a5004615240a380c301b204c2011c1a5004621ec1a5854900d60194244841f10e218ac43a82af12010bde20f8070855f0e7401f41a5804636c209ac72706fa3772011c0230c8e236206cc1f100b5008e011805a81af0d2c1ed40c98d1a19aa034c68f07c5008e064803f1aea00fc06c80d70d22008c1e189010ef1008e01f8727004601a40328462804700fc1bd80150046404206cc1a501b2215c01f81f100ce01941a5856f018503667a380150042061c09a40c980d2019406c80c905f60abc23141a59a0a035e2b780d6826b04c443240d7807e00540338065028e008406181f1026100fe011801501ae00fc03480650192036417b822908c5035e0348065007e036406482ff034a1c8c03382ef0e660d3c06b88b9026a2b9206bc0d7019207f43b181f48e6700fc034806501b2032417f8ff108c515d63488d42807f00fc434805b0e661dac2ba887a8ed7401c399887a8ed31a346a147338e6606923b2c37f01521a4c15d476386fe1a4475741ef8e3e35aa0d2c1a5112a1c8c033854903de0cd444d41ef80ce01945a9806900ce222444d83371a5e0e0c0f741a5912a06942a4c56f00b5069639187631d8a225406b80c900d2019c03280c3028e2d4c0fe81f5034a065c4798e650ce6152445e8337086a32741c18da50b12230c47388f70dfa3f6a2a4c06700d604e461b8c3d0a9230fa3b1c1351ab91c8e39188cd0c6a219a391c8c70ec62344391805a8ec718c446686e300d601a431d8ff311951d8613e83708ebf015c505475d8a5e34b208ac6cd0d921b3c3118fc102291d6e347842310c509263a982488eb3176c6d984170bf91d4e2ee820d0bf1063e0c7886a8e9b29247888a6084cb022c6c8418f84ca063c0c48ba88e6b1cd431d89228e6b246c491863f12e91cc66c383b08c2318440df472f86ee0daa394c56f0a8d1bde69385448a9b15346724167838233dc1a987a70ed2059a360c71f214d184e29b853500650e1636583848c23012c6b080cd1f1a1b0410686130c2222ca309c6131122012c6b080cd1f1a0834559822e8c27012c6b080cd1f1a1b04106861311651536671854d18651bd64a382ed12d91b06025820d083e08ba2e5c67f0a1a232219ec71f158e172c19e85c68d3b032c066845b0e31179e34685e704ea19aa342c37704ee391a1b2c1d306ca225a33bc0cb01be149a331c3970cb30dd41b546518bca12ac33844c5898a0002327c40f20690afe04282bf0f91192e08685268adb15b42af8a448c5f1c841cb80108c5309dc1c345698ada28ec2b48a5a8c4f02a43498f1c8c4b1a144d9867b14c1186e33f88408c331b94563461784aa189a2a5c6cb0a5e14c42a584b48c1b14cc09846098c7e24622f4ccfd0d962b222e4c92d03c624ea2dad0791d6516be20d84968b571a7c67745a98bb21b422d3c1d71c6916860e7823c8b1f19d41aa438582521fba1acc38506b116065658544859b0b341648cae8ac7249c0f189328aaf3d342c3454f82ba16222a5c69f15dd14262489042867b042c19e43b985820ee2250c4a12015007e2f5801e89f315bc37a431788ea0c5a27bc7271dd113ce0868ea289df07346f444ed806e30d2259c71f04b902b60d180ac8933120445544978d123a9a245c1010915124e37d865889070de4801447f8dbe187a23ec39f1d7911a61849032889b1c9c7d6444187de2d3a18bc4fd062d10fe07e8508887b01543d844398262015c79c438f89f60e3a21bc2df0cca3bea21ac6c715d110ce80e8cf8881304bc09687ee87c7106c26d42e185c2092a1ebc1dd03c624aa1abc5b71a3a16021aac35706aa28521e5c59710c10d5e859835686cf0e141b343b9804a1a4c7e3438d891e3c2a1c5c15d0b190dce2b98da686cf0c1418d41238ae2050408b81230a850d8e2eb8ac886af0d5c4f4435d9e72233c78543578c92256a1aac64712b50cf627f8034866b15944e94333875a3f32118c52f202608c2198c58b0b0e074c363871a8653162c2c38ec90d8e1b2c6c486c10e363d4433843278d46361a190c6e51d810c6615d82b106ee2fba18bc5c11c39096612c88df17490ba608481fc85b7250417489e10c7e26ac16d87250dbe1bc429f89ee85d30ba4370871d1b16405437889411a8e0be4231831f0a761b42174c6cd0d96250431f89ab137a0b6e31a89ac83b30cec19e82e103b10b3e6378c2b029e2cba165c2e104990b1e2b886f6858b12442ab865285831a2c7e340718d1201c20ffc06303fd0ad6030861e853306cc0d5837921110a2e0b485e91b363efa137c5910ab6158a12ec6e30d4e1c4a12dc41b1999096604888df184a0a4c617425781da00dc7728e2884ab3aec6b84253819a3a82128c0fd016108fe3718716847b39d438b423b89e23bc211cc0df1f1508de0d7804f035908b602a80510361030613380c08447) (q (ReplayFast.packedGroup 6 0x91e3908f4884833d0c35f841f0dd217fc1208247073a0eb41d78f8d0dca3bb46d9834f028210d41e34247912a17fc776841f048d09063748f430d7e17fc20f86e50bae227c3848eed10da22341ce83af074e1b3c1a7802121120c8412086111bda08a4432822d03f22f9a436c895113d17fe20f89ef0bfe17ec1ce86cb10c70d3c03085448d7f1b947a186bf0d221ffe435886c8d7f3d0c372886310da21ac2fa8eed111a175c6d9903d1bda14bc38486c31f760904114805100b6379c35f86450ffd1afe7a186e510da21ac38488630bea175c6d9903d1bda151c374857709663bb444686cf04aa2acc34b86c31f7615646f389af0d7d21ae2eb8007212621ac2fb486391663d0a2f9c5f310c522ce425886c8aaf1b2c2ab8f5a9157231438948a9882a3cea450c3871d1e1a8c25648958dca225244dc05100aa06ca35fc6d306aa272c77c86bf0dae23944e482671339225e06e80208bff1b942ff88958e0a1c5a448c5d71fe60fbc81e48718c8e21c2434c41710d122362eb89ef0bee37541e348898d1e1d6c666812d048d21fe16f8f6e90f71c9c6a048758c26161a438c63112b1076679d875b00c31b1436686cb03b2045c0a080dd03aa01821efc3df02120bea436c645155d212e2eb86e7000e27bc2148417207e215a1e3c00710950efe1df83c690d740f412088698bae10a442b48678846147a123d093000e17dc36586c5109504ee7ca813a80c31774123806090c714e4368486188521dea42fc0cf01be07ea341c6e5075e1c5a19cc68311f50a2e00c80ae84870a2c6264237846e02bc611413d8dce0ce419d8243027a390a42ec52f0da1215e2d3877c874b0eb407143a387460e94071485187de40e2426c6cb0812150a05ec30716e204cc05e484b887a151216bc4fd04a9060e08c8182856b1b9c16b82d90569129e2c3909f1702129c2548f6890930c1c1bc8fc5074e210e6658340907f0904845483d9dee20ee096803287370e6c07148038e021b423ffc8030ffe24c2417c0a9035d20ae39381f1002120a610d82848b032b2c00a438b9a5a05fc104858086b70d6c247838a903f078c694433d9cfe1b8c19e48038b2a166c519480182d23da23ffc593125d1ff637187830da11fbe34f87ee825304a40d480328fdf0f346b887668fcb1c640e7845a8fb71b8c34f871a8faf033c06f81f48fa7014c18047cda0b6065c7ba462f8c5e0e5c42e87cd184605b417947cd872e0aac151862f03320dba3e5cecf07bd1f0623182028f7f0f1476347b19d8e0f146c547a98f521c5a3d7c39d0ffa1daa3d5c6ab0e31016e02d81b08f533c2c83747a7830a308a3cbc9e50c7e253a3c7cad908551e3639a878b8dba3632360c3ad0d811e264f1859713b91e1e69d82330e350ae61bf82b8801741ec11e800b0e2d1bde81882548c2f1b2c367861681ff03fc0584015802a1bda132c01504c9184e00a8612870b00541c2433d802a0cf221ec0150879102600a84088f0b00547a54783802a1fba2ddc0150b75003600a800c806b005401a4781802a3e923bec0151fdd1dee00a8f0e8ee30054802476f802a2faa3b6c01511410bce00a82f28ed7005484e4763802a42823abc015214503e600a80f889070054241474f802a3fd2399c01520d90e4e00a83928e4700546cc4641802a1902380c0151cb10fd600a83f481b7005406d46ff802a414a330c01520bd109e00a84268ca30054436462b802a3d8a30ac01519bd16a600a8eee83d300540f440e3802a038a019c0150065169e00a8d2689e7005469544898d26399221cc5a70b990ff62c4899f0b150f5e6fb8f5a86c3099c11142ff9d92162a16ec6931aed0b6e00a86e309662faa164c6931dcd0a1e1438bef05ba1c5215cc69301520ae2157c69705490a3e3638ea907f902e613b901f017107262148fb70a8902ce0598b23009e1512093c015214613cc54240d99e3e32dc365808d894a02345b9858a816f005430987570065021636586c50b0e19847ad404d81b20bfc026852f024e1514042856d00a602dc36e852f149e3b1c7838f0b0cc20d9436840b786f23caa026c2ff024e368c2bb80d905fe0214147852f024e1514026871f0b123d94665834914ee29e40a58a66810b15b400a82ff0a5e049c2a28da31d7e0a3c06c86fb055e02dc34485d920fe414c3688db50dca1b742bb85ad0e3e16247328f0b1e2a332c1b0835f09520d241c38a91153e2a7453c8aa10d4a021416480630392122427a80e301ca389205bc0d905fe14bc75f81270a8a02dc1f88f0a816f005421587d902f602da157c0150dc6177c34f86d1061a0c3c829906d0ca20da42c6412785fe0abc2b1812b051e03641eb853f087207e42d48055009e15b464d81bb05b6273c38086ff123a277404981db024d16a617f843901b23dec098456d8df20d5221cc2ff1e1203621ebc2ff01b23c2417f852f0a82015c06c82af0ac61b7414783d70ada16340bd84388adb005429785411d7e0fc425290530b52406a1ebc1f90df228e452183d70abe2a222b1c6dd0ae21522157c2ff0a5e0a3c06c856d1ace0abc38f85891eca332c1a48a9f154229e42a989de855f0bfc06c8f09002a0bfc75f852f0aee150402b80d90ada0fc482982af051e1be40fc8a890ac60f5c252901b0bb21b44372883514fa076c470456d9e160bfa2b4c0150c29) (ReplayFast.packedGroup 6 0x5da476c7091e3902f637283a7017919be476866f0a0600d213ac275016d25be34186e512dd18366d2860d1e79103e34584a3081e136a20ec0a50839059620c8164857309d415c49ad8a7e06ca4d5c17106e126a62518032816f05cc05b499f8a3236a2253c6c7094d267671083da90e719b421e43cd879a3d8413e80328cdb00c4700428b933a120a11bc2370516061224fc22b133106de74288af036d06ee345837704ee06ec05380a10616022437f876d10e60eac4ad849f0cd9267613e876c920b1a7c48240d98a2e2ec205cc4a501b202e23bec5df0ef924061b28611841621722f2c7270c210c2e2f2890083b3108c0ec413d861604f2435c89f10d5261e33f904a82531dc409441ff889e07fa425c98710950f1e39383c690931b9442440b79d7e02da34ec71f0d3923364668f68933325dc7a149958a063c2a4c9c6ab0e2e140c6fb49119f06361a44ec89d094e2442228cb2108a232b24c8c37d06960f7243ad0311f091cce399887490871c7c3898ed50b991e9e183884306d91dee365877b0a890a2e14587a6846f07c41be82368c2f1b9c36182831a7620a407086168f4f07c421d87a6931f305c0be48d58d8e23524c4c47d0505261e20f89ee93071c846a0497f8a16159c4f1497d9f2a27ea4bbcaf104d924de30786f5802e121c3cb4389926e1bd2142c389050925ce79e89b90b4d25c67ce895a874b0ebc1d2496f8c820eb4563496d89fe1c622b5c56b130a157c4c64947923225f40498946926f0bbc49b4969845a27424adc6a50d46038a4acc3051d85254631f897c850f086c143494d8e420e7c853493785d626a245ec52f06ca22f249ac94d126e164c49a494d8b36165452843858d9a0e124a2c6810cfa250a2eac5d502be095a4a0c15f0a5a095a468cf2911a1092634482488ad715ac2b2897e92770e840be49398b3a0102499c49704d924c623e8f6e924709dc491492f8cea34d2496cd550d5524ae2ff87968927124424949298a061c4a46bc66f0cd21a947b748c9975a2654000471b91ae32e2126c24d05962322119cd3b04661c521c4c27f1b261a9438d433188423cb2194c331065102ae1c48be51612052c60c403b9e3a013c03980ab09b6033c746400f8076003a493c4c517e50cde19b836c920f15a44838032921f186434188cb075a3bd417f48b99172136a43cc50d10f102360428f1f011a2222482c6e3121d172648285c892470dc44398208923b037414088728c57356431549178b36024c5bc49119fee038a487c5df1ec2302c30f487386d6074c1b8425984b2052c4394909921213242c3490d8d0219f44d942fda0f20bf2485cf531e0d217e42f8e568c273afc3098588920f080448048f79a3e23da482c1dd03b628c2481c67f0cfa2952480c4a31d55178615882bb0d1a2f72063c089011e031c06a85e091ff38cc32548fb8a1e142c4bb40618bae018247cc5051b0d23de51a850d1489238647089608fff1dac3ff433799960cda47acd671ee6312a477c8ef165d23ce6628153185523c647886050c0e33fa478ccbf0c063322477ccbf08ae330a476c66b0cda023c2b448e7819a03740fb48e59212190434a444b9c3e07da219c43308962eec5ae48e39ee6293a470c1391309237e09c8a20889733cc2258b5691bb022404784dc91b7042c29246d785b21aaa2e7c6e309661b5c7d587630b9d23666b98e5691a3234442748d58a661ea2468c87d08461a3c83f8f1d00a2005479780ab019e040425a8d8e919b00bc0be48cb8dca3d6a3b2c4a10e010b4e3b282b905a62f72464c2e30e29231e43784da9187213c2118f2f044e005242acebf10a922f6371820b0da122e6437848486af16741ab48b3843e0d8a011cbd70eca008c15c48a98846408244ac41f0aed223603e8fb91a8e41323bdc12f025a1dea444c6c7158d08864a682211331094e12985a890db050c0a2812120891e1643681db1e3228ba16acebf0f0905de0138176856b0b5415a47af872e1eba213c7ad084d082e364820a81730ddc05c46838e3e1a0a3d6c5db11511dc62988a3686af16441ab426f8df609ba395c0c70ee1167e2cc859e858b017439542578cf20b1210bc68f042d06e637c81b883cb12ec12b40f581ea0792002c1c3000915862c98560832316640c847818f5a1e023b6d05d0ed921c660b814490db24a40f1893880af007405380571e391f0e79f8f0684171b3c10585888c572fbc31045e18a4e13721d5c3ab075218aa2d0c5a1158d10ee0f8908d0232308a136c64704da09044a4426d84da3d0a19ac5e10876103c29a8c8884db15b419a906920ce18c4323826d066a21c472d8df312a22552136c6751326396c1364335a0ce0cf4323863120ce0904374856f06961f0c19a898290c71c1438382b28f0b12cc38f8e7f0d521e123e1c143106a14cc2a1440b8dc61522009c0130f86102a3ffd0a507c11b5e28e82da8d7f13fc398433d8ade001c19e46618dae1b6450d44e38832138a138c1d50e2d05de1bb802f00321db4330827102ee038a200c475080118460f585cc8abb15745034557884622221b2c6c50aad082e1b28ac6802f005c10545ff9d2e2d7422e8cf8886b1a3c73243c79b3e2d2484642419e861b941208689092e107c3ff42419e861ba435f841f04821a4444f85f70d960f1c1ce8862878f1b2c2a28061069e))) (q (q (ReplayFast.packedGroup 6 0xfc63781cd02820064022405f889203ac65f803f18de38345fb8bc5199631840c686b3039a0504013806d028a0414120805f1982034447886211426316467a813e80bf12ec0f2863500bd03ae01f8c6f1c1a2fdc5e28ccb18c206340e68141021e012c65e80ed08e211cc0758cc481db359c6638005198103ae0ac8b2e81a30b642818e4a818b3c0c4394075998a23cc0ac8e0d17ed017e01b89f90e821d2407680971a2a061c2d681f680970414025844908c201f4597404b978a012c03a803f18de01b4597805d097e3a7402f82891d961d443f488450b5a0ba401f8c6f07a20f641448ecb0e8e32ec03680c5059a0a7438540c5997603b404087d1012b07140e0841a80bf00fc6378e9d19762cbc02e80ed0102041404a818719ce017c3a34095807e31bc74e8cbb00da2cbc02e84bf01da020408280950fc6017e17d82bd00be331a04ac8450b5a112a03ac04b165e32d45e28075097e1d2c3ea882501d61ac4144828d19323324657820f086e0b7c1408cc10c9a114a03accb5105e2cba025cbc5008a012c0248c9917ee17b425f804300da103425f80ed007e31bc3a587e719ce14440c3818d0b5a0534630406d89d6331a01fc105007e2cbc0368c2b029238ac5fb4045820a3582009cd851efe326465780450bda0814009406d999600fc597806d17ee055c6628e8b197a31845fb8189198e01d4224848108f2330c27a80f70b6622a47048bc480eb041403e406d807e2cbc0828074807f00fc03681d702aa2fdc16781170642050a01fc06d03ae056c6628cc702aa2fdc16780ef0d9e1b2436680f5178a00dc0ea8313065e0c1c1848cbb0a7e32f40b4803f197e13d444b8753006e331c0de80ef031612f46608cbb006e331c02e81d1012a32bc1668166812b020413f80c50512332404a82d10efd00fe08b814119960344630818b097a33041fb886f087a187c64c80c5007e32ba0b4c53f197a00dc0368449117611846b38cc31b7a332c660816918c2061c25e41d580da075c0aa8bf7106a0b3a0e8c7ad197600dc040805d020a3a4c3e38de10e921f2404a82c305120bec65a40f580da075c0ad8cc502aa2fdc16780ef00ba21dc41a81d118c2020c0ea8cbb01ba013c0448cc7037a045c189830706121c0409883e7030e184c29f80f5195e0b341a98167144a15fc66083f7197e13d445d8f9682cf0d4c04185a302cd03d665d81d704fe0a2414d82a1196a0f6c12783b501ea259c2ce8964824304846ef48a9897e37e46734877859e04840a0442791e6052c213482f8e8609823d6c53f197917162bc8fd0801f2cbc127800f193104162e28cb5021204146378b2f0f5a05545fb47ad80da032c6e882ce84c3098427646b38d6632d22e2c5c50d66330a3a9cccb18c117160838b2f021631bc06582cf02aa37445fb44278a7e2fda20dcc61199630aa20ac75313e90ae651d81fc84eb1a341bf82bb1cda028c13a4277805e2b2c79684ac80df01bc5eb837f105e0464045842700de2f5c1bf882f0232022c3d6822680df01bc13b812d082a17646d08f9d044e0ae40194415882a26ca13bc06f1f3a230a037c06f06fe1a442e288a880df0b7443b8fd500de1eb413b84b480df01bc085806f1be2106c29348798cfe21e22dec34f13710a4e2af82928b33131c6a6838f0a3e38545658fbd1e6d12f61f584bd047627dc04b45618a5a158212cc1dd0b3216f2000c2590002249a4dac01b1d6125f64be845d08aa2c524becc8708d62c421c8c33700490dae4da895c866f0dd4735827d060e36741b58391066e1b944be433787220dd4183833693b304bc2d349b594be26924a4c305129122661be8898934f175c36f903d16fa03841718d711c9925f61ba87a6928f1c746a147a7860e25f43d348e981c23baa177c2ef11d1095e2c9825691d325ac17589a68d8312cc34186c101c5115e1a58975128e115a113c227044a00ca2ddc6d11ad204942dd48bf92d6078c4c542219342078c11089d885070094141483d881215123fbc059083e23a233aca37089e119458842578ba619d469882570fee1f7c35684c084a32a0c1288a708c531a3c6e242778a5e230c797883c81730ddc05c85d90c5209dc6d0830b0eda1bfc79188bf1a5a26d237bc6f71ae1214e2b78f3c89cf139c7378852947f033406583b089cf139c25c8844947b00e47714969855a25a251dc1cf1d8d22ae75d88aa947302642c44a3798fe11745874a3581c238b2519cf851ed1282e0d98a0b03610ba617480dd1bf528c67ea8e56923b24740bf902294432fb458a814b183d115e5e58abd08ae2f3250acf730e2511462288caa93731b1c4dc44f5997e13d466342ef85de0bb44a145dd8bba2854609492d925a293a1b5cf95209e0daa2eec6910bba08942fe4a158d96365c2d34a0b83960ba22b0c59d0ac1280638e8d4493f721bc22183f90b0d27a64b790ac93cb1a2443d48618df616744c348058d0226923dac52f2026409a106c8610ef504ee106813a82670c1c099836c8b070a642a244c586ee3f1219cc6d506710a4e2c188050f69000600084c505262fea220c169088127860af8a0493a705a43b849cb8e0a1c241f2475f825e1d7c2a2413f940204fa4e4c49d05fd0cc6097833093731b2c3678e769367128c6f849af8be21c8c212812f0a8d23f618388fc92470ddc49141778746) (ReplayFast.packedGroup 6 0x3de650834a81eb41d42fc40f38bb617f2078cdb31c0a2c12077c3951ff103b6127845681d733b46788bff147a2d42073c3930cb10346136834706d6093c2288974817f07cc0f5894d0966038a05ace690e2d02be41a8daf0a8902b641a8daf10d9025e3988237012b1b1c44e4083809e04640ce8130810308d400240758f6a2b22036c3671f3e2afa031c0630e6a09041a3824105f2191c31d896b12be0bbc36c89810aca3394701856f117d018e17c822b07120dac1a78ca280bf011c0f4405d847a0eb438b40479eb60b945634045930614bc44c86930d163c5c02280cd00ba08ac0238ca100be19cc5278ec70d2e0e0c4ab8355127a252c2e9894906c1017e136895c80bb3284025c24b0dc63f2a023c045019a425c7fb909f00962cac02380539fd63b1a023c68b008e0f0c46040478e4208fc023404b808a0df40f6872107ca00441ce8463111a336c1a54045a12e3fdc84f80e31aaa427c7fb90970ed61c8407190a70089011e390871919421b5c4c8404591321de201fc72116a900f638487050f96272a01bccd70c0e3462009c5790969003e2bc8d4c800b00fc6378013165e01d40078bc500262cbc073805d01020014661803f18de04142e0803703ee06d40e781cd198e32ec615803d089211d423d8cbf09ea32f42a983e9086237843e787c90e8a0b0c16684ed196a0584460403d807e31bc08280051986170401b867703ed00de01f8c6f000a330c2e0800f178a004c597803701ce04140c3803d1462149c28f80e109ca13f427d84ff096e32fc660809707da1d1c3de84950c9a22dc16e8282807b0014661847b197a11d465f83e9000e11240c3803f18de17040078bc500262cbc0738081020a00f413084ed196a23041748e9d02c2079c65d82cd001a332404a81fe807b003c5e28013165e00dc07380051986041439f87410f8a1d247aa8097199212dc27f852480270014661897b007e31bc0098e2f17ed00e6098811d0a81004e0028cc31a9e220a007c005198600fc637803d0346003c0528013165e3ee46b28f3c80270014661800f0996330426b84b7007e31bc01e819918c2068c5fb8113030e052c0ac8c2b198a13bc05783c11d6a331c65d8cb509e215fc16180f10e59003e00780051986147c01f8c6f007a068c5fb8013165e052c6158159198a001466184ef039a022401c800d07920f6438c4039800a330c01f8c6f007a068c5fb8013165e05646628317197e11ec65e83e90892052c61584f50332318405781cd0072020c0898089196a270c07882c50aa23b8415e875711e1004e007803f18de00f40cc8c610106068c5fb8113000a330c0828fb9008e353c2248477197a32fc03183e9002632d429284ff0d5e3322007c03f18de00f40d18bf7000a330c2e08cc502b2003a01ec005198600fc63781051c122cbc01e81f70b8233144798159008a2fda01ece09165e01740028cc3091632f401f8c6f036a072c0e781cd18c2331c65d8c2b0106052c5fb8eb9015a32d425b84cb01e20b0c66083eb09e21d5411d400f9c122cba002c04b000a00fc637810500a603ac02f8b2f01a20414025803f18de014c07581f500da02d405f87270766001402f803d197e0a240cd82ad055632d412782f1001d03ae0028e09007a32fc01f8c6f039a30ac66385530a0e2cbc47788f30ade277a036c0530096001401f8c6f020a07ac02f8b2f00da03466dc8fd917ee00640a58141185501b6082803f18de0014025805303d6017c59780f30e4e0ecc01e8cbf09d2018c156819b19320a8c155806c80bf23ac72a873880a70014704803f18de041402581f7039a30ac0fc8005165e052c5fb80ad05ba36e2025c03d197e13a403180050a0e00fc6378105034606645fb8c6100962cbc477814b007230ac0e6805f03fa02bc029814513721512057c1c3198d014e1d98b2f01e6020c02983c11d6a32ec65a82c313861692029c053020a38c426c8c99043a0c04151806d996a093c3ca8cae80bf001401f8c6f03462fdc0258b2f02b23314079819918c2069c01e8cbf09d2018c08285c3198e1c2c0e1805f197a014c71884d9060202bc0078cb505461d0c15f8cae80bf001401f8c6f033231840d18bf700962cbc0ac8cc5198e070c2e185ad029630ac0e68039007a141c4778113010632fc02f806d198215fc273406d807e31bc00281a70e16012c59780f303462fdc0cc8c610226061c01e8cbf09d2018c2688bf912d232bc12781631d3a32ea02fc3e901e613a42a88d15058a0af425c8ee10b523304281869b1991012e7048004807b0014704803c808b013c6bf403d800a00fc637804b17ee36e40d180ad020a00f40e685bf1ca207da01ec005007e31bc0258bf7015a36e434981a3165e011465e803d020a30ac66381c70336072c0e78c611976020c35982a705362304166893e80972cbc01f8c6f029630ac6ef802f00962314036404b807e31bc597814b185607340a281211372183c0364045800a00fc637810507de01145fb8159198a11c481c806c808b02b40d18db909b2066c0e6853f11e5001602280051856012c65e8427165d01160258cbd020a0682002c6b3178a00fc6378105039a38340a2814119962fdc013810f18c206340228b2f02b2017c66280eb0aee170c66380051982034419540eb839a051409f812319e901b63568cc8808b)) (q (ReplayFast.packedGroup 6 0x191c4b1400b944619244b140098e3e3afc00480470dc639fc259840b047e069435486970ac601dc005820b00be14bc2b78f071e163cb442e80992052074c2478403099e13347bb85d101c60d7c1c0806b047a0c6410f82410e9a24bc3298817102217bc508405f801622f4023400b80ee011c38f81a505aa002c3678094801701dc02386e31d7e12cc02f8b2905aa0024785808512de132c00540859e16011c16a871f034a1b8c51940779e16011c38f81a5047e1b8c75f807705aa02144b78a331e620cb43fd4085808e023403bc04700ee175c371861080ef324c023840b1cfe01dc29f8f0b012e082c09880490a5e021449b40979e1601dc023808d85aa14bc042c0471cfe1aa438f81a5047e1b8c0048ebf0b12074c11e86411e2e200203bc71f008e069473f86a90d063afc7b280770c8212cc1fe8fb30d820404205806b19261b8c29788e5018a178203bd0ad1d9a3c1a035c109021a42b2023c563011a01dc856808500d6002475f871f012e1b944f4804706ca1aac2978f071e163cb4480865b0b76350c2fc8062812f01dc856806b0e3e025c85480cb1e160e3c796409780120d2403b90ad010a01ac75f809701c6041c4858be6812f02340358077215a011c35286c7012b161c4678544811b1c7c38c88cb00123d6c36385891ea21b1452783490b0e21bc17088f1142609b406480631196002438f87191eb61b1c2c48f510b0e01dc856808500d60e1c04c408589f613fc1eb406b80ee265c8568c9300d6025404680850ade263c78340858a5e0254042806b0416025c36e86d0812f1c7c04b80950b0e196c0358077215a02341038ebf1e2a00343428009010a324c09881c900c5025e0048095010a1c7c52788cb1eb61c6436385891ea20e1c0648062812b01ac03b90ad132e1c7c04b8515012a1b1c2c4890901a21c640e9835f1e7d034603b90ad012e145404a86c70b0e132446785890d8a145c4fd892d132e3afc4b7806b0932324c004871f1dae03b406e82e31e7e3c14098813f0392034204bc06b00ee42b404b8f5b09fe025204bd0ad0d8e20042c34095808e1aac7ad406b80ee265c85680090e3e025436386dd142e161c2c484fb033e2424385806b2152025c34e8522812f01dc85686c70b0e13ec38f871118e2264a035c0090e3e1a240358062812b01dc0238f5b0a5e161c2c4819f1086196c73240779d7e1c7c03b8095032e16242c586c71252017a04ac0771926002438f8095012e16843638a38812f3afc38f8f15012e1b1c2c3858901ae171c5f080f907521c644ad835c81af025c363858710de01dc04a85631c5e00242e083490a7e15bc09f8433125625dc4f5409780ee00242a480471eb61f5c29f890102461aaa04ac0770e3e1a0c7b287c280ef01dc46586e51d7e02544ca805e812b01dc38f8f6504161b94487808510b901de03b80951d8e1de204ac077012a002404b80cd019e03f451f85630e3e035c7ad86c70d8a161c2c4835f0e16044c78086931881044e004806281af0024355868500c5025e0e780091d7e025c01a82e50a060ec45fe81f4812f073c03b809500123d6c36386c50b0e16247a880d701c207d404b811301922eac158866d095d044e0048a4f00c5035e7ad80090e3e1f9450b81f4812b002475f8095146a185204ac1090e3e2b1c38c86c705b2161c281809480ef01dc78540978332094a03bc0770e3e1c640048f5b0d8e16247a88387012e02668248f2c812f03843eb81750fc901de28180770d5612ac22380950216040c2b1871f17c200241a4856f0bfe293204acebf04ca00d4444858880ef140c06680470d8e162435280dd18820024567843480133afc38f826900ee02540f881eb0ec602fc0f982ff01c63b1c56387190d4a1b1c2c48ecd013200bc25780d903e22344004409580ee058c134871f215a025404b8f5b12221c6436383a10f5e161c0be8f3f089a147401681131e9e0e1c13b4097826a025422680971942158c480871101ad04d60b180770f5e3b1c04b80f707b503b604686aa812f42b40b182d91cb90256856871f012e20ac563871905b2043404a4097a15a01dc0b18ca10f5e043409a8097149e0d2a04bcf0b00ee058c3d7844d06ca328413487111306217432d818a80ef058c65082690e3e038406780df00ee42b427d851512da13fc04b82fe80ef1c7c12e80df019e058c650826903e2272417f80b109f6140c2808a6312521c643638a39078a0f24016801905962ec403b8eed133203b20b1c2690e3e0dec799816702c605a416e858702de037c27d84a90a0605f48568719005a006421f83c920d62ce4158416f8e3e058c75f82dd06f601ac0c341639d7e2e040b3816f02c60e7c1348ca103120bcc09a85630695062e81884ae8313129c35f41878e3e09a40b381690b0e0dec257802f02fa026406585e505b61ffa0b4c6c70a6e24ec38b416786f61c7c2c4858b122214d4699850302aa12ba0b1c71f105625b417941598ae628140b185730ade156437d815882c71bec2b9856f0ab228344fe81dd03c6167449289db02c627cc44c8f4482c7261c50641618e1e19aa0acca0d0b7227f20abc8df14b505561bd806a829b14b449c414b883e125a0a4c7211ff504fe29785891e5a404c76e4123993614bc79680830fb1048620f8932823b015401c4113919a3b22082c14915d5) (ReplayFast.packedGroup 6 0x213a10ac2150b79097620c868b09b6426427184a31c12013c12e8da50efa094e129848684bb1a2c271804f0832136c33386652132382429d85a71172085423f8dab1371094e20c8475118d010e20c8c77096e11242718bb7090211d40218b0b18f2101c80b84ec828337440a085330a8908ee27184e109023c920e6c1cd035507d627e816e83db41c402641e583ca07d40f64235882e10a438042318c660132114c89f009903d61a580f48413144c77e41ff8a1601320fdce070536093a0fac64912a507b6859804c839f192402641bd8c8a07fa0dbc26d0f3206dc38281a4836f0c4c13681b70f31042617c8389068e2f22046c10903f5013604681bd13ce01340688796811b07b40e78797009a02320f6c9e7037b18d44a7404d8e121c140e787971e661a3c7ac804d139e266c17681cf16c601344e78673039e0edc3db873b200e1ad42b881ec809b01340fa8354809b08241a8864d0e0a073c36e87971f6208cc347894f13ba266c13382eb0f16073c026851f00ee1e244bf8a95037908260e789bb138d07d6344879683db159c03b41df8aee33f20e7c94f0c8e27aa0dec67f105a1cec2e5417f9ace3a020bec30d0ec104ee033814881eb4144033cd8900ce07c401b83971d220dd439086c70d92198c639800902fe00b41048e650de60e2c38c86911fb9019e3d88037013a1c8407a8025130615d43398ed900ce362207acd73006e0e5c39081f50e2d03c647d894e806f073c01b4067942e1f340ac8576806f1ec43bc80370d121c8438583cf1b1500de0de817d0a3e1764344809d142623dc57885f7027636d401b86a31f62176434480f515e21c8407882291a8226d4033417d9f62077c0f680cf019617643448231072e0bdc6d98eed11ae12b40be8f0684633b1c04e823083bf02740ef8971147608c66508005942609241a582350009077e7d88c4b070e26c449882f6837b07ac0f989710d121c841e08718813b3d0c7d8809c816f140c05b409d9e8625dc0de8f43013a22647768e1711a1076637d8636837b02740838f42813b06f47a1809d0e4225dc0ec824104da1a242ec88d7051e21d46b48285114107666c481bd9e8625dc6d98f43037a25dc36486c7013a40240ec81df114209b20efcf43126225da0ecce050cc506f67a1868f0d8a17dc2118f4280231c841d08e21002103260de8224816f21d425a409d847609b406481d903be127c0f680cb1d7e0df434682f3013a04c405b41df83b23afc390876b0ede1c643638ff712b507662548df7064d032611d80c9133208c4390815504d9032606481d90476127a064c26d13321b140e9823b07421c441298f830192077a129c72104da1c441948999053e197c38541df83be05f211fc41909b908f60bc8f7483a70e5c1ba81d31f5508ee4bb90131f621c8411d8da31e7217d46a0882284771ba411e823b1e5908f629f89328477002444a4105820a253a01bc0370c0a180c66740b99ef602e211ac9c5046a257211bc1dd02be0a4a112c6fb0e6d087e1bc828a81030d1c04040f3882e03ca082c1b512fa11ac22a810515a10876000893c841f14c472f41bd8cfa06f2105c68f2101081e74380df028102060408a12831b2c1c0c6400d801a293a102cd330a3d07fe090906483eb1b24331847d0dc60e5c39087aa83d3056420c85f11e390796502864712a5072e34081e1039507661bd81d283ab1b9436e834a83a71b74372834b03a61c841ee871905b20f7a040ca1d010226120e9cfb10dba1b8c3bc41af8e3200342e640ef86fa03741ca816d01de06b40d7826b1f020dba0e8c7272151073e39081a483973c6c4ea409393e6249404989a4839315d46d941c78e1213644d641c58daa35f20e1c59b0c3502de1bf8275113602da0e0c399073506f634089a2836b1c6c51040578d26015a0d3c9e1139904c670782ba804f00a4013813083434024117419f811e26a2098c0331f6a04c20cdc92f14ae01bc7c8401183ce00420ccc9a103ba0aa20cbc547009200e20c6c8af16820aca0c5c4190be237020c4c4d30a3d061e296813482df11046b841698daa255a0b3c3ab0e5d058e51d8de882c3012424341358abe1faa08ec17106160b042b4868b02c21db2089c42311a204742f4410d94c612ba01cc0390a8d0236046902e81f3023407c41078bb2379a001c0030fdd039e19f80e68203107c2ee407f8b3601fa04cc5930131025606f809481fb178c41f40f98bae3482076c87d1185000e350800281c725cc2a140d79f920762068c6e710d502e675f873280ff1a1c03f40998cf2130204ac0e10d7d02364d38db30d22424a03bc077140e02147d8808d14121b8c04c871d1456255404a808d141202144518691205e32541128868813302641368a0c813302644f8867f13ae023450480850d1a02e448f80d100161bf4742826301ae283436987030f4a349412089be81af02346698a0881a3023450483e3010902e605c8a070296278c3248954818b0e8c47e40b9817218ec50640b9810a1a344a3409992aa023450486490c7e278c72d8a06812f01bc05c408d8c6a2552042c955011a28343248084812b18fc503408d811a18c4504408d811a01dc503408d84da1a24742897712661fdc8304085a166278a03bc63f12a901ae2e08a30808f28d474f400b8016011c8598a2880bf2b241a78060808f)))) (q (q (q (ReplayFast.packedGroup 6 0x7942ac80350c76155c01cc6d30cc21bac3cf80c900ed00d602185571db20182015c027006200ec20c80af0086189c136802b0d1e226478e834705f238241c48f910346030c54b8044805700ec0218005004e00c420c8ed90c4e09b431280450a821b1c01581a3013e1e1c05781e5006a00e41a5803c8073189476c834d0072418c618403982ae08943f689c513fe27f201ac043004e00c420c86271306018a015c6c7006200a400280430076106478e8705005608fc05b871280571c2438286c7000a146428980510e2e00d43894027825e04b420c80430072009c84c84e1135e067c10b8ed904da24bc0224027825e0014021803b0ce61c2434786930d163b640138045135d009e0158291004d00e6097812d000a010c04480a9135e241c01c86730d1e3b64022c26d02b100e60548005025e04b40448033040226bc4838005008600ec4c1826d03360d340ac9063151d005602b870a800b010c00284f900721064043899f21320ee42a287710d9614cc022801500be02a4012821f0e1e0f3202fd09906f206cc78e821f04fa19ba022c4190a8a1b3c3b88087133e0de420e80a51406144c78e81b102da09940fe827b01cd00e620c800509f2021c84c8043025a04bc01c89af13b200cc02280a9004a128c207856908010116002841909f2021c0218039025e04b4270819f042e3b64136892f03d100e60978419010e42641bc803100723c7413e811d02f900e61bc80a9033a05f40124005883213e4002863b04da1a2c84c8039012e0f8c507403989f20014136868b0072138c01d809d083202bc1a681f9008a065c061404584da18ec23a84970ece283a01cc0450e0e106401d84f9000a09b43459099013a1ce401c80af13a60d340fc8be70a76013c04186ff00f20dc41b6866700af1c34368404589f20014136863b0832125c0d28a0e807310642a085330d963cf43459099009e01cc39c83cd0d3e22e2002c039008a00ec5088e5b0009011601c80430076106405789d3142221f472d868f0226234478e804f01061bfc639834d0b9207e45438c1b02b23e441bb8d79031a38240fd88e0807313e44e986d50bd6010c20c8045125e05642a08f3d00721b3c29989b500ae013c476891c808b1b540218419008a151c33e8158808b0114021805f0376360c491405f8d16106403284e300be12040cb40658daa17ac021804f0c1a0186486815880bf1b542f58043121a05640c540458086297436a85eb03ca1bec20c80450d1616ac1f1848f121a056442385410ff214ac2c28062808b106436a85eb008624bc0ac85411e7a00e436789b500ae01b2021c03b08323afc6d38f2d121615bc030805f066a09b4022806500861bfc0278069069a17240fc8c1b13fa04e44e240699d7e08f44d8894d01b608fa021c4191e5a017c0228065136a018419a8e5b1d7e01a4019804f00da017c02280651b4e018401d826d0ade106479686931aee0d342e481f9008501b60318663129a0a02034c41919263cb2032c52f08323cb475f8331025a0fd43fe404580c2017c72d803b04da24bc371833508323cb42978ebf008a0cc40968409006610f43fe8dad05a60c0c30f8697134a28444e69063138a0d544fe85d3044601b41c18fab13b50116030826d00be396c6d3856f1e16123c022806100be00ec1368da70ade106479686931aee0d342e481f90086020c78340438d26396c20c823b00862c2c12f883718d1018620c812280bf10643bc825b0aae04fa01dcca1007642cc1a780d6807700ec65080630ae6401c03140518e1609e426b88d519a900ee20c8693213200ec289851905ba017c2b98475069e035c03080511be21b943bc80fd00ca01a45d540518d2642641a7806101ae274c3bc80fd00ca028405380510065028607e86e7069e035c7688069056220dc2a5854480d33f943154065856a3aca030c0c50179017e20c86930076369c79e82dd00be183402b85410d9616d4027805505761c1c20c8197034a062a02fc5410d9617c4349909901520dfc4d78627009316d4098403b883200ec34984e31c12012412988b88093012401d869309c6029c20c8e11213240844e9805f0bbe215c34f85e680bf38246c0848680931b9c72d803b0d26138c05080a70832426470885291e5a14bc1b9864f093a1d942348033022e05dc59c8049069e01461d2813c80930dec0e08d3306760d041ea8d5910c501161aa8a1120c6406469c403b80760dcc0228e5b1942018a022c049083200ec1b98f2d008a1a3c314805f00c20efc123404580760dcc03184191e5a14a437280451696274c12188c502c1012601d86e50f6900ee10a820b0092014420c806510fa396c3478069117212d407080df028200ec7c6825d0a8a26e42d883bf069d0976776853b0dca10f201dc68f10fa1064314884f0ef600ea10ac0650d1e1d62032c04900ca0852105c04900ca382410582159696018a024c0510832411c66d8531042a01247048d611e421372032c0510832019466d85730dc21b3c81584db047e1c14704900d11561212032cca100a2106403284871b0201a403140659c12082c031405188321a2c27184db1c120144243806510dd085620c85730919014612e80510832151436385470d16136c333866509c6382419b8c0b0c3e094a028c4190a8a411c345909909c6085400a806300a2) (ReplayFast.packedGroup 6 0x5541aa8ca100ae02e43718d8700ae1a9c03c402b802a021c01581bd801202840af8721016e030c0aa82b706aa04f42e980bd128214b434c8257024605cc2b785ce8057002405086fd014e032442087f1005500563498d770012028405380c9002a021c7d087b300ee029401fc1e1007d005600480a10dfa029c04380c901861c7c0058e5102be029438187a506b2027c37286190d0600541c186410871013622a804c837711ac02641b988ba01320dbc459009906c622f804c835f113c02641a788ca01320d1c50f0099067e236804c833b10bc026419b8ab601320c2c579096106062bc818082f715e40c241798b1607920bac58d03c9059e25281e4829b05e40f2413989560792099c17b03c904760ba81e4820f14d40f24011807a0042077c1e701dd03163c582b880c300f41e3405d86f2018201cc7a70265005606e805c80130ddc0048489002a00e201fc8d3010500e60f283770012122403b8591000a02f4026852d0b3a156c28786330b6e31241ff81231012123c0ae86e30fda131404f86db0aaa10b401c8423041e031201cc0390013041c1aa80c9016e065c08e8ed9001201dc01f81e50922053405e403f82ce04e4371819b0d2e00fc0048077023a3b6405b81070ada14bc78480a5010e21e476f8c5e833702dc00480770a1a041c1aa811d027a174c0cb816710b6206c3f0880b1042100c05e856103ca074c79c818b814a060e2ac8f1282cf02dc083835509220e340f24139823a1de2004c11d0ef202dc083835500120794248811d027a065c1578e7e823b04e409180830d221924114410787c6059a076cd23017903262c7867d027a176433f8de7016d01d66ff808280df047433f867d016e01bc09e404380ea010c07680c91e1a0792076c1071db10326144811d00ee0324026850f04de02f2064c0430b5e1de203ac04305122412021c289023a028437e835501921a5c34c81230dc603b43908b4b0e2a027c1c1830520ee37ac02181831081010e371811d1db222642eb8075008503b606483550d32048c03b8183014a0bb4144812101421bf4002819b1a4a027c30b818b039603b4043419b8f461e943c881c5052a22cc09e40c9851204841aa81830372032409e418381da029a042c28902420d5405b819703360214286819d030607920cec289023a34dc40a88270d6a0bb465080a483371b9400481e51a6e20743dd8ac719420e0c6e780a4832f164c2cb81e5001201da0c6c50d016d062e17c8a8c83071b94326852f1052021405081210cf61be40b381830d2e2d2c05282ed03c60ef43d9880d069e2a3a0c1c52f0cf61be40dc813d137a0c0c0c186b91082195c6f5835a830714bc2a78fa882cf048c09cc6350105044e34f86e3007d03fe2c98492809f0de4052808901861c7c02780ad017a027c1a6863902720edc0eb8c330706370c0d740ed800a01342ab891a811b370c0438093014a078407f808d1f122efa05cc48f182a048a053c0ed000a013405c80c9027a190c05340b9822602e208dc0c90071044e2ca800a81db02e40048112819300140268fc920e103161b185d710fa089c08d80ec8173031400280c90a5e060c0ef813c802b1284349852f213e0ddc05c801b005a0c34139878102ce0054109872a8307031400280268173001482b8425017105de370897b0de1040e704807d1a8e040c065858282e71014026416d8cea01320b2c22b169214fc10e41619b5a09320acc6dd10ea04320abcd690341018618789aa80870184021413f80c2254209ec061142100ae030802a82130184084409380c2024a098c0611419048e0308a1282430184831411d80c2201208bc0610c11044e030893481cf018448140db80c2243206cc0610711035e03089b68193018452e40c580c22482061c061116102f603089fc816f01844f940a980c2294a053c0611231029603089da814301844e6409f80c2271204ec0611319025e0308984811301844d2408780c22492041c06112b902060308960803f018400f9037142101e643a84ae80e705cc0f2406d8a5e0792030c64700c101a6411854480cb0de4116821080c309040de863b036e257a02fcf2d03c9016e41e86d080af161c0f240519e0e0792027ce650e3e3eec1d388490d8619747e64049846a17ca022c0591d11010e80c8925139a269474d856d06aa02140f28989034e25645f487a50922071438189f3142229fc0c188d0807b0adc27b856f0f1900ee1d980628073001439a4035805a1602018cf0903c900a657e857f16cd005e0268a15002d009e31e804c801700240f24005a166002c0908004801700ec0148005804e002c002804303ca01dc49289cd046e27f2015c077124a273445389fc805318ec0db89c0804f009c38280d8804f214c0b2804f0ade1834005c4f90aae106401385450a56151c2ac80050086079401d8029013a18ec13686610d161bac419883110721fcc3cd880b00160d5c5168a27103e286a005c00b145e29641b38a1e80533b6420c80270a8a14cc2a3800500860564014837f121900a602d80a91219009e015868b1306009c014812f025a15a420c8031015240841bf8048806300ec20c802b0d16260c1a6899f004e00a4097812d0ad2082401880af05fa00d401c80631cb6092422383890a9a020201cc04303ca00ec31d85570aba00e201ac03b0086)) (q (ReplayFast.packedGroup 6 0x48a01dc5eb007500c63718122803f007c3448030805700ac052403d8dca200a01cc18d00ed007e01c801f00ee02f402e803d0b3a002400f8391008601740c6403d8012007c01280c30079010e2af801f00860024012813d00c2019409a81870a5600f4035c08f02e9019631f808080c305741ff811c80bb007c39083b880870024012804310aa00f2020cc6b164a053c614401f80120de4020801f0c5a018c0898778808321ec01c401f8e0a0024345801e807b0de408e806d0ebe0de408e803d02fa20ec4e8403d820e04e40ba40398012018a018c03900120de47328025130600c474286e30b561a7c01e814b02fd00f62478009004a00f437d80db1db201dc2c888470ff203b201ec3791f6a0474036817502fa1d7c09c874e806300e404f83791cca01dc037800902463f1c01280bd007a05f402e870f059600c42c8852d0b3a1de4625848f10de01045528aab0c162a2a02ec3791cca01dc01c809f017a00f43bc8379130639947da8009004a05f41b686cf0ebe120c03280f2807b05743fa811c807300241bc8e65004a0e9c3ed83790dca0e9c01c40358a060612019c119184100b601e802d010d00860ff80b6800b1c9c01080330b9a001428d851505ba00d43d7899c800b1c9c01985cd000a305c01ac727006617340958005004232840a2811117cd00ce3c5812b000a00840f580330a8e05042e08035016e07fc6888150806b04ac01985470b82237409580330a8a1b1c2a385c103e6001439380bf00fa005a019c1eb03e61e2c09580050042224c6508145028e170429c815103fe02dc409873480431e2c07b40058f1604ac4328021000a1ca42b780611db20052010c12b0de61b2c36387290ade10840e881f303d600846b08146800b0744002812b10ca1c9c1e7870b006e1a52016c00b0f160b740de40238dbe3fcc72685d7022a105438290410da1001e04d80750dbe363405c809b00ea017480a802d00f21b7c6c68007012e01ac60e80fd00661c8c117812d0ae6008c01a406b813601e4046805d000e01d436f8d8d012e1c0480a802d1a9e2d2417c86d10812213405d806b0356332c055802705dd017603a808d01361b7c60e805d01c213fc7e5862080bb01d40168079011a026c36f8d8d000e026436685e30f06102405d803509aa02740a28e570a4e04a40d980cd06fa2f5c02e817104fd017602e83b11d8d02763c1816b039a0e1204cc075011a026c36f8c2c812f1044209851e811b01d438e9040805b01d40548c1d00ea026c36f8d8d005a023426981f911160f3c7a0408d821614840fb402d805a01d403c809b0dbe025c0469015085604541f9408d805a023404bc07501361b7c6c68096811b134c03a809b11160efc763402d80ea01e404d86df1a9e001c046802d1996401c4458725202a14e408a86510da22b2c59c85df098e134c1648eff15ae20a4764816501ba3f2c456408d9a9e0144007809d011a06e4642857f18a9023657a857f162500b660e807501361b7c6c6851f10be16640c4867700f218043ae809918420604016810f023e049408c86d101c617442ef8d4f012e023438586ef18f206e4585408d813a0ddc1af849b011a1bec5328b1316222b74586857b0afa0c54681409d963206e4645409980ea026c36f8d8d0cee1d742cc8056812f009c3c2408d8372409203cc07501361b7c6c68421084a147a03ac08d083e025c03a834b00f1025e04d80d10bea212a046c13d00ea026c19e802680eb02e439a80b9027a18fc23d846f00ea001429280fb11b608e4046806d0a6614f414c8c21022e15ac443408d817211bc208842108f6026c0038403011a150c3b388cf02ea04643718783006636b4311408d827a00140738507011a1d9c1aa408d800a010c09f86fb0daa386a03ac0b9027a026c283840309f613f427f80750dce18747e987350d960d540028057027e026424887dd0fe218fc04e8d23012d01d605c813d004e13ec046853d00ae13f429f809b1a9e13fc31080e1017204f4002813f048a22bc2f1867106aa12441a58074811b026c27e84ff0c42038405c8735048a178c30e86c7017501e604680788137026c09182310136107c3bc40b9883e219a04dc09b0152073c28f8423040502a623d90068137026c20f878b0ef1026e3c581ec811b0b1c00385c10a7e353c5f38231024630740468735084621a4438408d805a03f40a140799a9e01e45af81b9183a33ea03ccd4f033e06dc60e8b5880eb34045ad815b02a631ec7068c38808716442c980a8807f01b402b402b8056002c04381db010e005406481d90f6618e4044402b80ee021c01f801503c200ac05080750086072c04440438766022406186fb0df20d5402181670d1604cc0a6805705da1b2c0838eab0cd20b7c13e895b024e00cc04d84de80eb021c03b81e1002a022405b81910eea1ee403a403f80ee0ecc00a808902ba00fc37d86f906aa0bb402180b7012614340468a9b15be29ca021c16702f100fe00a8089010e01dc0f080c91e361ecc03a402b810e005404480a701921bf47d087030f661ddc37e835100ee07840648043016e0eec176891706a6064200ac0a7010e032400480a1002a02dc01580a51f421ecc01f86fd038637ac064800b02be0d6404f86190706065201fc03f00ed00ae00a800901421bf405380c90e4200ac416881900da) (ReplayFast.packedGroup 6 0x143c590070ae6003480a8859006a0dec1ba83cf015e005c0fa851f0062379c666875b0d960154034403182da08ac0cc8014802f00c400b80df1ace00fc7648028806b001480a800d200e15cc0578039006a005c6b3816f007e037c01d80290066151201ac03500ce00148038573001a1e2c0468039006e3d0201cc005001a401c2b9878b11b2001480385730f163d0401a80390c96052201cc005200e40543c5857301c213f427f80390c42147c00290070ae61c943478f051c6608ac3e04035800a1e2c8038573001a405439280351ae600f404a83e1040a23fa01ec005200e1e2c00680351ae6037c80a80af0ae600ec2a28f3f002e359c014803e80770014803800d01be15cc036875d000a298c0144035800a401c80a80af0ae600d43d88030807300141258fcb0d9638fa01bc68f0de900d600290070ae600340b7878b1e82147c46c868f05ba05b41158199000a401c2b9878b001a236480a8725016a05bc00ac041034e06bc593400d800a401c2b9878b0e4a0df400a9015015a008c376888d001a037c0f380ef0cee00c637b8017804a005c016c1a7035e2dba012c1bb036201345b2401796d2310c0a78c80801b00140158881200e008c376837d0ae61e2c3928983002e003428f81490992135c6118c650f51005e002802d1306401c2b9837d004622343769015002a1e2c39280170dea23e437b862f02260092016c0051306220480380230dda405400a837d0f161c943488e610d121dec2fd802502b2226c813853b11aa06b2015c7b1000900a60158029005a069c0378b02805b34342bf8c66805306ec0d88028805700ac0dd81b116d500ae5bf81a71a1d008e6c58004803f164402e4015800a0df47a08005200e14fc29c837d0ae61e2c3929015003e1bb401580150d22175c73086891122008c50c80250da236b40748310802b0014803801f002a1efc0e34015800a00ac803801f0dda405429f853906fa15cc5658e15002a1a342ef8a190da204541888d6707de40e41b48670802b001480385730a72007c3768157005600541be90150d2a04ec70a878f01460ac42f088e90c5500ae00290070ae61e2c0c4802b00410056002801f200e14fc1be83d3002900ae0029007003e1bb429c901508ce15cc6da837d111a02b429f83c3078a071c08284630bea0112010cec7000900460088b58803f00148038573111636d41be878b111a007c0c480118102004200fcb59000e020200ac1b3038e1f4a008c1bb19f1003e3c580048013022c0354005823602f40078721000a16b400480c90abe005405b8039010e08dc12c859f03ba01b44038ed900223ec43858093016629b41e78a74802b02dc00f88270f3a0054007837d000a157c00787210b5a002406480390796075c650809f060a0c6c1c18bc0803f003c0088982802b003c4c18807002303240028597001220543d0800f0e421bf41a88339101a04f435c86bd1f621a240448355024241dc0158654801f001400a800f000a02dc05e859d0abe2f52007c06d012e003c00280b70012004400ac80f0f76029406b89ec802301b428685970dfa004462f840303161502008c06d1db2029420f81830a81003e00280b70a1a16b400486fd0192147c06180a5017a066c007806d002a123c6b38011100e0f2c5ea81e1010e014403990730806317c551855307e23b6453d84291ea6083401e40118a1a165c2d680111019005600280b7017a003c01f40118aee2aa2007c19b0a1a2184284859d0a5a410c35b8ed906aa2f542478689101216ac3f68123033a1552005cd67007d0016008800f002200141aa8077002a04f409f800b0b26124415286970085005605b871f0aea002c1aa8491003e048c2598185002a035c45a8a990042011c553401f8016124405380090dfa032434c8c15103220b404386bb0ba900460028011026202940058355016e124400483510242065c044871f0dfa1cf404f86e50d0608cc0168a93010a00d400f833308b500b632b80d300570e0c00f4011800a004403b401f8d2e1a640188714802300241aa80c90016022413380b70022021c0af80fe80230d54004826700160d4406481f10022020c175801f103a1e4c14b80910135007e0058355016e124400482670e420d440608d3702461a5c37184b303de08cc0c28cdd07863362002c0770e3e069438f80050ed2002c00483510246005406180871db2057c08080bd004223d40ce8a811546305c0c0400f805a01da002c00f0e4201dc00281a50ef10016002800b016e065c044803700120d444f280870126057c0c987730fbe074400f400f80ee029401d813d00120d4434485d900161c7c578849711ae171400780e10d461f942e6401f83fe01fc261840302e6123c248813d06aa3a3c038887f1895002600480a1016e026404e82f90056007c1a78a96803f023c0058593003e0d5437c80c90e061eec027402b8056020c17c834700c602a4049810881531ce40588b231f3603344f7824b049d00ae04e82f9074e029404380930c3201dc01581e104a10276173813b01b1026e611843b02f5026665080f4812f123c02b400980120282047c01f00120092046cd7302dd02060dc804d16b901e636686c90c3e14143fd407595aa06e4603406f96ee15fc5bf40658346244a030cc91191a15fc62b405d83462ac2021c6991cfe))) (q (q (ReplayFast.packedGroup 5 0x3c02f800b004a00b4038851f02da0154097877b00c6409c00680148023008c02383251e91000e02180350022000c1014011806a05a40218559001e147c0788011025600e402f802712f22604430898a8073010c00780f10a3e004409580351d162b2c0208767040500d6022849715e23e740244033804a00b2017c05109fe0172014ce8b0205004601181d5008e012c0118035007600e46a381d5005e14fc29d802d0052011c23486cd009e40f403c816f006627bc008403383920682014cd6704aa1b4406a80df007e10240198028805b00b4039404f863e0bd2017c02303aa011c0258023007200d403a84431e6a351c01783fb07de0fe401d8445009e00fc06f817b005101d66a3802d0a7e01ce5b481b91a0d00160bb8004801b00341104071801a058c002406f821a0012035c005001a0312034c00d05dd019e00682e880c72804002405d925a001202cca3b0009015600688a480a700347ea4051949e0012027cfff00090136803800480971bc400240478e3a0012022c6e10009010e2b98004807b00340fc403b801a0d1201cc005216600ec01c8bff007a30140d3888f15a900f601d8039007a2ffa020c005001a15c474382071faa06d201ec00d146a3a1a01dcc0700ea06dc0d78c0f1d16301201cc039180a069c09b8ad4807321443578c10806f00345258dfb036900d68598004806300341a280228057238c002401f801a0dfc0d98a0b1bb6178200dd09b1a8e017a00bc8c9035e2212008c027039e255a006c005200e00441a18573001a00c407c801706f61c946998acb0286007c84d853f0056006c0e78104803f00140188017200e15cc3c5801e806300140068017200e15cc00886ed068614fc29c8725129a02d402580390036188431186a7188e00c4002909b08c6001c0828a3b0b52087200dc005200e0044376801711f23baa006c017000e001400b90070a720044376803500721c941a18161016a15cc6da909b0a7e00343c5803708c604144738a3b003500e602c9026806f014c0024035800a401c00b853900221bb4392834302c202d42b98db5213614fc3c582dd1f62147c3d88045020a118c018c3c30e2d007e0c48ee6803700140088343200e05142b980171b6a426c376853f0a7200343c58463020a35cc2d4821d04360a0457882028023005c0038005200e005c2b9909b000a005c8038573111602046da8010802f001480a800d200e15cc3c58559002e3ee46a3807b00fa344409b81bf00be006c00c80cb019e30842a286cb09e617ec00f82191259007e37d81cf02d225140188199003e2682018c18f004e245200bc005200e005c3768d8a802f) (ReplayFast.packedGroup 3 0x14fc29c8e8b0086003c0238045001a00841d38325075a002c1438423000206d401381a31315000629c8e8b001e00f402980670b520002005c0431d1614fc005800d808e011406f805904e23a1c082400b8046000c02180270462003c078853f0a723a2c0228021074e0c7419283ad07e606d401b806f007a014c03585a904aa039402e80eb137a01a40ab801e8013008c0018043001e011c022801b00da004401083af074e0c741d68287001214fc00583f3001a041401e805300ce16a4000806f00ad000629f8043008a06a42118063204e000482a8942801b001c004c02300da0114010831d0da2004400480430036)) (q (ReplayFast.packedGroup 2 0x3c02380030086002400080071c123444002813700fa351c03d80290196033c00c801d00aa3084009801700ca0182003c0230002010c0228007006600ac0058255063a0082005c6a700a1001e01180010006010c007804500e2147c0638021005e0c7419182d702da188c02a86cb00b5000600380230006) (ReplayFast.packedGroup 0 0xc40268043039e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25832 : (runProg 6 (evenMask 217) (s25832,get4 s25832 0) p25832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h56 h64 h76 h84 h90 h106 h107 h110 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25832 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5391 u26 26) u90 90),Z811,Z811⟩,⟨Z1706,(R Z7132 u28 28),Z1706,Z1706⟩,Z2613⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z6265,Z1072,Z1072⟩,⟨Z1862,Z7463,Z1862,Z1862⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6773,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),(R Z7755 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3182 62)⟩,⟨⟨Z649,(R (R Z5159 u84 84) u107 107),Z649,Z649⟩,⟨(R Z1547 u90 90),(R Z6878 u111 111),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2316,Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,Z5492,Z877,Z877⟩,⟨(R u106 Z1753 106),Z7198,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2662 u116 116)⟩,⟨⟨Z289,(R (R Z4286 u26 26) u90 90),Z289,Z289⟩,⟨Z1108,(R (R Z6559 u28 28) u111 111),Z1108,Z1108⟩,⟨Z1902,Z7503,Z1902,Z1902⟩,Z2863⟩,⟨⟨(R u65 Z427 65),(R (R Z4945 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R Z6796 u28 28),Z1370,Z1370⟩,Z2078,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z686,(R (R Z5201 u26 26) u90 90),Z686,Z686⟩,⟨(R u127 Z1589 127),Z6900,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2408,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5685,Z958,Z958⟩,⟨Z1814,Z7265,Z1814,Z1814⟩,(R u52 Z2681 52)⟩,⟨⟨(R u7 Z315 7),Z4408,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6724,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1945,(R Z7591 u28 28),Z1945,Z1945⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5061 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,(R Z6819 u28 28),Z1393,Z1393⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3352⟩,⟨⟨(R u7 Z719 7),(R (R Z5321 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,Z6942,Z1635,Z1635⟩,Z2498,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z989 52),Z5858,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1831,(R Z7322 u28 28),Z1831,Z1831⟩,Z2757⟩,⟨⟨(R u71 Z332 71),Z4532,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z6751,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u110 110),Z7672,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨Z615,(R Z5100 u84 84),Z615,Z615⟩,⟨Z1481,(R (R Z6845 u28 28) u111 111),Z1481,Z1481⟩,Z2250,Z3425⟩,⟨⟨Z774,(R (R Z5355 u26 26) u90 90),Z774,Z774⟩,⟨Z1656,Z7064,Z1656,Z1656⟩,(R u121 Z2547 121),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z5398 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1735,Z7154,Z1735,Z1735⟩,Z2629⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z6335,Z1076,Z1076⟩,⟨(R Z1868 u116 116),Z7470,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z368 71),Z4702,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z6782,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2036 56),Z7799,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u126 Z3208 126)⟩,⟨⟨Z653,(R Z5168 u84 84),Z653,Z653⟩,⟨Z1556,Z6887,Z1556,Z1556⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5570,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1758 106),Z7207,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u56 (R u52 Z2667 52) 56)⟩,⟨⟨Z293,(R (R Z4295 u26 26) u90 90),Z293,Z293⟩,⟨Z1116,Z6673,Z1116,Z1116⟩,⟨Z1911,Z7516,Z1911,Z1911⟩,(R u127 Z2869 127)⟩,⟨⟨Z436,Z4985,Z436,Z436⟩,⟨Z1376,Z6801,Z1376,Z1376⟩,(R Z2082 u120 120),Z3318⟩,⟨⟨Z695,Z5245,Z695,Z695⟩,⟨(R u127 Z1594 127),Z6918,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2426 u63 63),Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z5694,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1818,Z7278,Z1818,Z1818⟩,(R u56 (R u52 Z2685 52) 56)⟩,⟨⟨(R u71 Z319 71),(R Z4434 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6735,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,(R Z7596 u28 28),Z1953,Z1953⟩,(R u121 Z2957 121)⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6829 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2194,Z3373⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R Z6982 u28 28),Z1640,Z1640⟩,(R (R Z2502 u110 110) u111 111),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z6029,Z1044,Z1044⟩,⟨Z1836,(R Z7401 u28 28),Z1836,Z1836⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z336 7),(R Z4590 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,Z6756,Z1193,Z1193⟩,⟨(R u7 Z1984 7),Z7705,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071⟩,⟨⟨Z625,(R Z5120 u84 84),Z625,Z625⟩,⟨Z1490,Z6858,Z1490,Z1490⟩,(R u12 Z2260 12),Z3443⟩,⟨⟨Z788,(R (R Z5359 u26 26) u90 90),Z788,Z788⟩,⟨(R u1 Z1663 1),Z7074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2556,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5406 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),Z7166,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2652⟩,⟨⟨Z247,(R (R Z4262 u26 26) u90 90),Z247,Z247⟩,⟨Z1086,(R Z6455 u28 28),Z1086,Z1086⟩,⟨Z1879,(R Z7480 u111 111),Z1879,Z1879⟩,(R u126 Z2816 126)⟩,⟨⟨(R u1 Z389 1),(R Z4908 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),Z6786,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2052,Z7819,Z2052,Z2052⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z676 u30 30),(R Z5181 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1580,(R Z6891 u28 28),Z1580,Z1580⟩,(R u62 Z2351 62),Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z5636,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,(R Z7228 u28 28),Z1787,Z1787⟩,(R u56 (R u52 Z2671 52) 56)⟩,⟨⟨Z297,(R (R Z4308 u26 26) u90 90),Z297,Z297⟩,⟨Z1123,Z6715,Z1123,Z1123⟩,⟨Z1921,Z7571,Z1921,Z1921⟩,(R u56 Z2888 56)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4994,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1384,Z6809,Z1384,Z1384⟩,(R u121 (R u106 Z2117 106) 121),Z3322⟩,⟨⟨(R Z703 u110 110),Z5299,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1600,Z6928,Z1600,Z1600⟩,Z2461,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3911 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z5730,Z973,Z973⟩,⟨Z1822,Z7296,Z1822,Z1822⟩,Z2735⟩,⟨⟨(R u71 Z324 71),Z4462,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z6741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z7614,Z1960,Z1960⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1447,Z6834,Z1447,Z1447⟩,Z2204,Z3380⟩,⟨⟨(R u71 Z742 71),(R (R Z5341 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,Z7042,Z1646,Z1646⟩,Z2507,Z3661⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4166 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1051,Z6057,Z1051,Z1051⟩,⟨Z1846,Z7416,Z1846,Z1846⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4604 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,Z6760,Z1203,Z1203⟩,⟨(R u7 Z1992 7),Z7718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z631,(R Z5132 u84 84),Z631,Z631⟩,⟨(R Z1498 u125 125),Z6865,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u106 Z2280 106),Z3449⟩,⟨⟨Z800,(R (R Z5366 u26 26) u90 90),Z800,Z800⟩,⟨(R u65 Z1692 65),(R Z7079 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2592,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5474 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1749 106),Z7191,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2658⟩,⟨⟨Z270,(R (R Z4272 u26 26) u90 90),Z270,Z270⟩,⟨Z1103,Z6509,Z1103,Z1103⟩,⟨Z1897,(R Z7491 u28 28),Z1897,Z1897⟩,(R u56 Z2826 56)⟩,⟨⟨(R u65 Z418 65),(R Z4919 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R Z6790 u111 111),Z1360,Z1360⟩,⟨Z2069,Z7826,Z2069,Z2069⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z680,(R (R Z5195 u26 26) u90 90),Z680,Z680⟩,⟨Z1584,Z6895,Z1584,Z1584⟩,(R u62 Z2364 62),Z3548⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5676 u107 107),Z940,Z940⟩,⟨Z1791,(R Z7251 u28 28),Z1791,Z1791⟩,(R u52 Z2676 52)⟩,⟨⟨(R u7 Z306 7),Z4352,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z6719,Z1127,Z1127⟩,⟨Z1925,Z7583,Z1925,Z1925⟩,(R u57 Z2935 57)⟩,⟨⟨(R u12 Z503 12),Z5036,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1389,Z6813,Z1389,Z1389⟩,(R u106 Z2164 106),Z3328⟩,⟨⟨(R u7 Z710 7),(R (R Z5316 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6938,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2477 u64 64),Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z980 52),(R Z5796 u107 107),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 Z1826 52),Z7303,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2744⟩,⟨⟨(R u71 Z328 71),Z4506,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z6745 u111 111),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z7637,Z1969,Z1969⟩,(R u57 Z3022 57)⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1470 u30 30),(R Z6841 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2242,Z3386⟩,⟨⟨(R u12 Z769 12),(R (R Z5346 u26 26) u90 90),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1652,(R Z7050 u111 111),Z1652,Z1652⟩,(R u121 Z2538 121),Z3668⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4176 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1060,(R Z6195 u28 28),Z1060,Z1060⟩,⟨Z1853,(R Z7446 u28 28),Z1853,Z1853⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z344 7),Z4644,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6767,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),(R Z7749 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z641,(R Z5142 u84 84),Z641,Z641⟩,⟨(R u126 Z1536 126),Z6870,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2295,Z3472⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5384 u26 26) u90 90) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1700 65),Z7100,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2608 u116 116) u122 122),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5393 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z7133 u28 28),Z1712,Z1712⟩,(R u52 Z2619 52)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,Z6305,Z1073,Z1073⟩,⟨(R Z1865 u116 116),(R Z7465 u111 111),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z365 71),Z4676,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z6774,Z1235,Z1235⟩,⟨(R u71 Z2019 71),(R Z7759 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z650,(R (R Z5160 u84 84) u107 107),Z650,Z650⟩,⟨Z1553,Z6884,Z1553,Z1553⟩,Z2318,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z5525,Z887,Z887⟩,⟨(R u106 Z1755 106),(R Z7199 u111 111),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2663 u116 116)⟩,⟨⟨Z290,(R (R Z4288 u26 26) u90 90),Z290,Z290⟩,⟨Z1112,Z6633,Z1112,Z1112⟩,⟨Z1903,(R Z7512 u28 28),Z1903,Z1903⟩,(R u127 Z2865 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z4946 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z6797,Z1372,Z1372⟩,(R Z2079 u120 120),(R u126 Z3302 126)⟩,⟨⟨Z689,(R (R Z5202 u26 26) u90 90),Z689,Z689⟩,⟨Z1590,Z6903,Z1590,Z1590⟩,Z2412,Z3594⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5689,Z961,Z961⟩,⟨(R Z1815 u107 107),Z7267,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u52 Z2682 52)⟩,⟨⟨(R u7 Z316 7),Z4414,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z6725,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1948,(R Z7592 u28 28),Z1948,Z1948⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5067 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,Z6822,Z1427,Z1427⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3353⟩,⟨⟨(R u7 Z720 7),(R (R Z5323 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z6948,Z1637,Z1637⟩,Z2499,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5864,Z1023,Z1023⟩,⟨Z1833,Z7325,Z1833,Z1833⟩,Z2758⟩,⟨⟨(R u71 Z333 71),Z4536,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z6752,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1976 u110 110),(R Z7690 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z620,(R Z5108 u84 84),Z620,Z620⟩,⟨Z1484,Z6849,Z1484,Z1484⟩,(R u12 Z2251 12),Z3427⟩,⟨⟨(R u12 Z777 12),(R (R Z5356 u26 26) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1657,Z7068,Z1657,Z1657⟩,(R u121 Z2548 121),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z5399 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1736 u42 42),(R Z7155 u111 111),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2632⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4256 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z6437 u111 111),Z1077,Z1077⟩,⟨(R Z1869 u116 116),(R Z7471 u111 111),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z369 71),Z4704,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z6783 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2042 56),(R Z7800 u111 111),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z654,(R Z5172 u84 84),Z654,Z654⟩,⟨Z1574,Z6888,Z1574,Z1574⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5589 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1761,(R Z7217 u28 28),Z1761,Z1761⟩,(R u52 Z2668 52)⟩,⟨⟨Z294,(R (R Z4296 u26 26) u90 90),Z294,Z294⟩,⟨Z1118,(R Z6705 u111 111),Z1118,Z1118⟩,⟨Z1914,(R Z7523 u28 28),Z1914,Z1914⟩,(R Z2874 u120 120)⟩,⟨⟨Z440,Z4987,Z440,Z440⟩,⟨Z1377,Z6806,Z1377,Z1377⟩,Z2083,Z3319⟩,⟨⟨(R Z700 u110 110),Z5252,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1595 127),(R Z6922 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2427 u63 63),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),Z5696,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,Z7283,Z1819,Z1819⟩,(R u52 Z2686 52)⟩,⟨⟨(R u71 Z320 71),Z4446,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z6737,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,Z7605,Z1954,Z1954⟩,(R u121 Z2961 121)⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6831,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2196,Z3375⟩,⟨⟨(R u71 Z733 71),(R (R Z5336 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,(R Z6994 u28 28),Z1642,Z1642⟩,(R (R Z2503 u110 110) u111 111),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z6031,Z1046,Z1046⟩,⟨(R u52 Z1837 52),Z7403,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z337 7),(R Z4594 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1195 56),Z6757,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1986 7),Z7708,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z626,(R Z5121 u84 84),Z626,Z626⟩,⟨(R Z1495 u125 125),(R Z6860 u111 111),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u12 Z2261 12),Z3445⟩,⟨⟨Z794,(R (R Z5361 u26 26) u90 90),Z794,Z794⟩,⟨(R u1 Z1666 1),Z7075,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2560,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z5410 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1743 106),Z7175,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2655⟩,⟨⟨Z267,(R (R Z4264 u26 26) u90 90),Z267,Z267⟩,⟨Z1088,Z6469,Z1088,Z1088⟩,⟨Z1893,(R Z7483 u111 111),Z1893,Z1893⟩,(R u126 Z2818 126)⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z6787,Z1341,Z1341⟩,⟨Z2057,Z7822,Z2057,Z2057⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R Z677 u30 30),(R Z5183 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1581,Z6892,Z1581,Z1581⟩,(R u62 Z2356 62),Z3534⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5655,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,(R Z7238 u28 28),Z1788,Z1788⟩,(R u56 (R u52 Z2672 52) 56)⟩,⟨⟨Z298,Z4322,Z298,Z298⟩,⟨Z1124,Z6716,Z1124,Z1124⟩,⟨Z1922,Z7577,Z1922,Z1922⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨Z493,Z4995,Z493,Z493⟩,⟨Z1385,Z6810,Z1385,Z1385⟩,(R u121 (R u106 Z2119 106) 121),Z3324⟩,⟨⟨(R Z704 u110 110),Z5301,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,Z6932,Z1606,Z1606⟩,Z2463,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 Z974 52),Z5736,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1823,Z7299,Z1823,Z1823⟩,Z2740⟩,⟨⟨(R u71 Z325 71),(R Z4478 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z6742,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,Z7617,Z1962,Z1962⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1461,Z6835,Z1461,Z1461⟩,Z2207,Z3382⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z7043 u28 28),Z1649,Z1649⟩,(R u57 Z2512 57),Z3663⟩⟩,⟨⟨⟨Z164,(R Z4168 u84 84),Z164,Z164⟩,⟨Z1054,Z6059,Z1054,Z1054⟩,⟨Z1848,Z7418,Z1848,Z1848⟩,Z2772⟩,⟨⟨(R u7 Z341 7),(R Z4614 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z6761 u111 111),Z1210,Z1210⟩,⟨(R u7 Z1993 7),(R Z7741 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z632,(R Z5133 u84 84),Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z6866 u111 111),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u106 Z2282 106),Z3455⟩,⟨⟨Z804,(R (R Z5371 u26 26) u90 90),Z804,Z804⟩,⟨(R u65 Z1694 65),Z7083,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5475 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R Z7192 u28 28),Z1750,Z1750⟩,Z2659⟩,⟨⟨Z286,(R (R (R Z4278 u26 26) u90 90) u107 107),Z286,Z286⟩,⟨Z1105,Z6515,Z1105,Z1105⟩,⟨Z1898,Z7492,Z1898,Z1898⟩,(R u56 Z2832 56)⟩,⟨⟨(R u65 Z421 65),(R (R Z4921 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z6793,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2071,(R Z7827 u111 111),Z2071,Z2071⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z681,(R (R Z5196 u26 26) u90 90),Z681,Z681⟩,⟨Z1585,Z6896,Z1585,Z1585⟩,(R u62 Z2368 62),Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R Z5678 u107 107),Z941,Z941⟩,⟨Z1794,(R Z7252 u28 28),Z1794,Z1794⟩,(R u56 (R u52 Z2677 52) 56)⟩,⟨⟨(R u7 Z309 7),Z4356,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z6720,Z1128,Z1128⟩,⟨Z1928,(R Z7588 u28 28),Z1928,Z1928⟩,(R u57 Z2936 57)⟩,⟨⟨Z519,Z5040,Z519,Z519⟩,⟨Z1390,(R Z6815 u111 111),Z1390,Z1390⟩,(R u106 Z2166 106),Z3335⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6939,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2479 u64 64),Z3619⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,⟨Z982,(R Z5800 u107 107),Z982,Z982⟩,⟨Z1827,Z7308,Z1827,Z1827⟩,Z2748⟩,⟨⟨(R u71 Z329 71),Z4508,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z6748,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1971 u110 110),Z7638,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1472 u30 30),(R Z6842 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2247,Z3388⟩,⟨⟨(R u12 Z770 12),(R (R Z5350 u26 26) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1653,Z7054,Z1653,Z1653⟩,(R u121 Z2541 121),Z3670⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4182 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1064,Z6213,Z1064,Z1064⟩,⟨Z1855,(R Z7447 u28 28),Z1855,Z1855⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z361 71),Z4650,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6769 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2007 71),(R Z7750 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z644,(R Z5144 u84 84),Z644,Z644⟩,⟨(R u126 Z1541 126),(R Z6871 u111 111),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2297,Z3488⟩,⟨⟨Z808,(R (R (R Z5386 u26 26) u90 90) u107 107),Z808,Z808⟩,⟨(R u65 Z1701 65),Z7107,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2610 u116 116) u122 122),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z5395 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z7147,Z1724,Z1724⟩,(R u52 Z2620 52)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,Z6307,Z1074,Z1074⟩,⟨Z1866,Z7468,Z1866,Z1866⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z366 71),Z4680,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z6775,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),(R (R Z7763 u28 28) u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z651,(R (R Z5163 u84 84) u107 107),Z651,Z651⟩,⟨Z1554,Z6885,Z1554,Z1554⟩,Z2320,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5551 u107 107),Z897,Z897⟩,⟨(R u106 Z1756 106),Z7203,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z2664 u116 116)⟩,⟨⟨Z291,(R (R Z4292 u26 26) u90 90),Z291,Z291⟩,⟨Z1113,(R Z6641 u111 111),Z1113,Z1113⟩,⟨Z1905,Z7513,Z1905,Z1905⟩,(R u127 Z2866 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z4950 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z6798,Z1373,Z1373⟩,(R Z2080 u120 120),(R u126 Z3303 126)⟩,⟨⟨Z690,(R (R Z5206 u26 26) u90 90),Z690,Z690⟩,⟨Z1591,Z6905,Z1591,Z1591⟩,Z2423,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z5691,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1816 u107 107),Z7273,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u56 (R u52 Z2683 52) 56)⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6727,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1950,(R Z7593 u28 28),Z1950,Z1950⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5068 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6823,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3359⟩,⟨⟨(R u7 Z722 7),(R (R Z5325 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z6961 u28 28),Z1638,Z1638⟩,Z2500,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,Z5969,Z1030,Z1030⟩,⟨(R u52 Z1834 52),(R Z7333 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2761⟩,⟨⟨Z334,Z4540,Z334,Z334⟩,⟨(R u71 Z1175 71),Z6753,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,(R Z7693 u28 28),Z1977,Z1977⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z621,(R (R Z5118 u84 84) u107 107),Z621,Z621⟩,⟨Z1485,Z6856,Z1485,Z1485⟩,(R u12 Z2252 12),Z3430⟩,⟨⟨Z782,(R (R Z5357 u26 26) u90 90),Z782,Z782⟩,⟨Z1658,Z7071,Z1658,Z1658⟩,(R u121 Z2550 121),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5401 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),Z7158,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2633⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4258 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z6449,Z1079,Z1079⟩,⟨(R Z1870 u116 116),Z7474,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z370 71),Z4716,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z6784,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2044 56),Z7803,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3244 127)⟩,⟨⟨Z657,(R Z5176 u84 84),Z657,Z657⟩,⟨(R Z1578 u63 63),Z6889,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R Z2346 u110 110) u125 125),Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5619 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,Z7222,Z1765,Z1765⟩,(R u52 Z2669 52)⟩,⟨⟨Z295,(R (R Z4300 u26 26) u90 90),Z295,Z295⟩,⟨Z1119,Z6713,Z1119,Z1119⟩,⟨Z1919,(R Z7524 u28 28),Z1919,Z1919⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u106 Z473 106),Z4989,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1378,Z6807,Z1378,Z1378⟩,(R u57 Z2095 57),Z3320⟩,⟨⟨(R Z701 u110 110),Z5253,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1597 127),Z6924,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2454,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z5700,Z969,Z969⟩,⟨Z1820,(R Z7287 u111 111),Z1820,Z1820⟩,Z2719⟩,⟨⟨(R u71 Z321 71),Z4450,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z6738 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,Z7612,Z1956,Z1956⟩,(R u121 Z2962 121)⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6832,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2198,Z3376⟩,⟨⟨(R u71 Z736 71),(R (R Z5338 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R Z6996 u28 28),Z1643,Z1643⟩,(R (R Z2504 u110 110) u111 111),Z3649⟩⟩,⟨⟨⟨Z141,(R (R Z4154 u84 84) u107 107),Z141,Z141⟩,⟨Z1047,Z6041,Z1047,Z1047⟩,⟨(R u52 Z1838 52),Z7412,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z4598 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1197 56),Z6758,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1987 7),Z7713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3107⟩,⟨⟨Z628,(R Z5125 u84 84),Z628,Z628⟩,⟨(R Z1496 u125 125),Z6863,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u12 Z2262 12),Z3446⟩,⟨⟨Z798,(R (R (R Z5364 u26 26) u90 90) u107 107),Z798,Z798⟩,⟨(R u1 Z1672 1),Z7077,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2576 52),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5413 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z7178 u28 28),Z1744,Z1744⟩,Z2656⟩,⟨⟨Z268,(R (R Z4266 u26 26) u90 90),Z268,Z268⟩,⟨(R Z1098 u30 30),Z6473,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1894,Z7489,Z1894,Z1894⟩,(R Z2821 u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z6788,Z1353,Z1353⟩,⟨Z2058,Z7823,Z2058,Z2058⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z678 u30 30),(R Z5185 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1582,Z6893,Z1582,Z1582⟩,(R u62 Z2358 62),Z3545⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z926,Z5661,Z926,Z926⟩,⟨Z1789,Z7244,Z1789,Z1789⟩,(R u56 (R u52 Z2673 52) 56)⟩,⟨⟨(R u7 Z304 7),Z4328,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z6717,Z1125,Z1125⟩,⟨Z1923,(R Z7578 u28 28),Z1923,Z1923⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u12 Z497 12),Z5010,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1387,Z6811,Z1387,Z1387⟩,(R u121 Z2126 121),Z3326⟩,⟨⟨Z705,Z5308,Z705,Z705⟩,⟨Z1614,Z6935,Z1614,Z1614⟩,Z2472,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,Z5741,Z976,Z976⟩,⟨(R u52 Z1824 52),Z7300,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2741⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z6743,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z7622,Z1963,Z1963⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1464,(R Z6839 u28 28),Z1464,Z1464⟩,Z2210,Z3384⟩,⟨⟨(R u71 Z748 71),(R (R Z5344 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,Z7046,Z1650,Z1650⟩,(R u57 Z2518 57),Z3665⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4170 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,(R Z6061 u28 28),Z1056,Z1056⟩,⟨Z1849,(R Z7420 u111 111),Z1849,Z1849⟩,(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z6764,Z1222,Z1222⟩,⟨(R u7 Z1995 7),(R Z7743 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3120 u122 122)⟩,⟨⟨Z635,(R Z5136 u84 84),Z635,Z635⟩,⟨(R u126 Z1530 126),Z6868,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2285,Z3456⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1695 65),Z7084,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2605,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5479 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,Z7195,Z1751,Z1751⟩,(R Z2660 u116 116)⟩,⟨⟨Z287,(R (R (R Z4280 u26 26) u90 90) u107 107),Z287,Z287⟩,⟨Z1106,(R Z6535 u28 28),Z1106,Z1106⟩,⟨Z1899,Z7496,Z1899,Z1899⟩,(R Z2851 u63 63)⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z6794,Z1368,Z1368⟩,⟨Z2074,Z7833,Z2074,Z2074⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z683,(R (R (R Z5199 u26 26) u90 90) u107 107),Z683,Z683⟩,⟨(R u127 Z1586 127),Z6897,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2402,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,Z5682,Z942,Z942⟩,⟨Z1797,(R Z7253 u28 28),Z1797,Z1797⟩,(R u56 (R u52 Z2678 52) 56)⟩,⟨⟨(R u7 Z312 7),Z4362,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R Z6721 u28 28),Z1129,Z1129⟩,⟨Z1931,(R Z7589 u28 28),Z1931,Z1931⟩,(R u57 Z2937 57)⟩,⟨⟨Z531,(R (R (R Z5057 u26 26) u84 84) u90 90),Z531,Z531⟩,⟨Z1391,Z6817,Z1391,Z1391⟩,(R u106 Z2171 106),Z3341⟩,⟨⟨(R u7 Z714 7),(R (R Z5319 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6940,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2480 u64 64),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z983 52),Z5821,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1828 52),Z7309,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2749⟩,⟨⟨(R u71 Z330 71),Z4524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6749,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1972 u110 110),(R Z7646 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z599,(R (R (R Z5086 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨Z1475,(R Z6843 u28 28),Z1475,Z1475⟩,Z2248,Z3390⟩,⟨⟨(R u12 Z771 12),(R (R Z5352 u26 26) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1654,Z7060,Z1654,Z1654⟩,(R u121 Z2542 121),Z3671⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4184 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,Z6219,Z1067,Z1067⟩,⟨Z1857,(R Z7449 u28 28),Z1857,Z1857⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),Z6771,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2010 71),(R (R Z7751 u28 28) u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z646,(R Z5146 u84 84),Z646,Z646⟩,⟨(R u126 Z1542 126),Z6874,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2306,Z3489⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),Z7121,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2611 u122 122),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R Z5397 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),Z7153,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u52 Z2623 52)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,(R Z6309 u28 28),Z1075,Z1075⟩,⟨(R Z1867 u116 116),Z7469,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z367 71),Z4688,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),Z6780,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z7798,Z2030,Z2030⟩,(R u126 Z3203 126)⟩,⟨⟨Z652,(R Z5167 u84 84),Z652,Z652⟩,⟨Z1555,Z6886,Z1555,Z1555⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5553 u107 107),Z909,Z909⟩,⟨Z1757,Z7204,Z1757,Z1757⟩,Z2665⟩,⟨⟨Z292,(R (R Z4294 u26 26) u90 90),Z292,Z292⟩,⟨Z1114,Z6653,Z1114,Z1114⟩,⟨Z1908,Z7515,Z1908,Z1908⟩,(R u127 Z2868 127)⟩,⟨⟨(R u65 Z431 65),Z4979,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z6799,Z1375,Z1375⟩,(R Z2081 u120 120),(R u126 Z3306 126)⟩,⟨⟨Z692,Z5241,Z692,Z692⟩,⟨(R u127 Z1592 127),Z6906,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2425 u63 63),Z3608⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5693,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1817 u107 107),Z7274,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u56 (R u52 Z2684 52) 56)⟩,⟨⟨(R u71 Z318 71),Z4422,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z6731,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R (R Z7594 u28 28) u111 111),Z1951,Z1951⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z545 u107 107),(R Z5071 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6826 u111 111),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3372⟩,⟨⟨(R u7 Z723 7),(R (R Z5328 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,Z6964,Z1639,Z1639⟩,(R (R Z2501 u110 110) u111 111),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5991 u28 28),Z1032,Z1032⟩,⟨(R u52 Z1835 52),Z7372,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2764⟩,⟨⟨(R u7 Z335 7),Z4546,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z6754 u28 28),Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z7698,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z623,(R Z5119 u84 84),Z623,Z623⟩,⟨Z1487,Z6857,Z1487,Z1487⟩,Z2259,Z3441⟩,⟨⟨Z787,(R (R Z5358 u26 26) u90 90),Z787,Z787⟩,⟨Z1659,(R Z7072 u28 28),Z1659,Z1659⟩,(R u121 Z2551 121),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5403 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z7163,Z1739,Z1739⟩,Z2651⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4260 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z6453 u28 28),Z1082,Z1082⟩,⟨Z1871,Z7479,Z1871,Z1871⟩,(R u126 Z2815 126)⟩,⟨⟨Z387,(R (R (R Z4905 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R u121 Z1280 121),Z6785,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2047 56),(R Z7809 u111 111),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 Z3246 127)⟩,⟨⟨Z663,(R Z5178 u84 84),Z663,Z663⟩,⟨(R Z1579 u63 63),Z6890,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2347 u111 111) u125 125),Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5632,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1773,Z7227,Z1773,Z1773⟩,(R u52 Z2670 52)⟩,⟨⟨Z296,(R (R Z4306 u26 26) u90 90),Z296,Z296⟩,⟨Z1121,Z6714,Z1121,Z1121⟩,⟨Z1920,(R Z7568 u28 28),Z1920,Z1920⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u106 Z484 106),Z4991,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1379,(R Z6808 u28 28),Z1379,Z1379⟩,(R u121 (R u106 Z2115 106) 121),Z3321⟩,⟨⟨(R Z702 u110 110),Z5264,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1598 127),Z6925,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2459,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z5703,Z971,Z971⟩,⟨(R u52 Z1821 52),Z7293,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2729⟩,⟨⟨(R u71 Z322 71),Z4452,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z6740,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z7613,Z1957,Z1957⟩,(R u121 Z2963 121)⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6833,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2200,Z3378⟩,⟨⟨(R u71 Z739 71),(R (R Z5340 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,Z7018,Z1644,Z1644⟩,(R Z2506 u110 110),Z3651⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4162 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1049,Z6043,Z1049,Z1049⟩,⟨Z1845,(R Z7413 u28 28),Z1845,Z1845⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z339 7),(R Z4602 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1200 56),Z6759,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1990 7),Z7714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3116⟩,⟨⟨Z629,(R Z5130 u84 84),Z629,Z629⟩,⟨(R Z1497 u125 125),Z6864,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u106 Z2279 106),Z3447⟩,⟨⟨Z799,(R (R Z5365 u26 26) u90 90),Z799,Z799⟩,⟨(R u65 Z1689 65),Z7078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2585,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z5431,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z7189,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2657⟩,⟨⟨Z269,(R (R Z4268 u26 26) u90 90),Z269,Z269⟩,⟨(R Z1100 u30 30),(R Z6493 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1895,Z7490,Z1895,Z1895⟩,Z2825⟩,⟨⟨(R u65 Z415 65),(R Z4916 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6789,Z1358,Z1358⟩,⟨Z2067,(R Z7824 u111 111),Z2067,Z2067⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z679,(R (R Z5193 u26 26) u90 90),Z679,Z679⟩,⟨(R u127 Z1583 127),Z6894,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u62 Z2362 62),Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5673 u107 107),Z938,Z938⟩,⟨Z1790,(R Z7250 u28 28),Z1790,Z1790⟩,(R u52 Z2675 52)⟩,⟨⟨(R u7 Z305 7),Z4340,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z6718,Z1126,Z1126⟩,⟨Z1924,Z7581,Z1924,Z1924⟩,(R u57 Z2933 57)⟩,⟨⟨(R u12 Z500 12),Z5034,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1388,Z6812,Z1388,Z1388⟩,(R u121 Z2128 121),Z3327⟩,⟨⟨(R u7 Z707 7),(R (R Z5314 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6936 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2475 u64 64),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z977 52),Z5748,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1825,Z7302,Z1825,Z1825⟩,Z2743⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z6744,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1966,Z7626,Z1966,Z1966⟩,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1469 u30 30),(R Z6840 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2212,Z3385⟩,⟨⟨Z758,(R (R Z5345 u26 26) u90 90),Z758,Z758⟩,⟨Z1651,Z7048,Z1651,Z1651⟩,(R u121 Z2535 121),Z3666⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4172 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1058,(R Z6131 u28 28),Z1058,Z1058⟩,⟨Z1851,(R Z7445 u28 28),Z1851,Z1851⟩,(R u62 Z2777 62)⟩,⟨⟨(R u7 Z343 7),Z4642,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z6766,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1996 7),(R Z7744 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z637,(R Z5141 u84 84),Z637,Z637⟩,⟨(R u126 Z1535 126),Z6869,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2293 u76 76) u107 107),Z3458⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1698 65),(R Z7097 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2607 u116 116) u122 122),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3822,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z5488,Z864,Z864⟩,⟨(R u106 Z1752 106),Z7197,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2661 u116 116)⟩,⟨⟨Z288,(R (R Z4284 u26 26) u90 90),Z288,Z288⟩,⟨Z1107,(R Z6543 u28 28),Z1107,Z1107⟩,⟨Z1900,Z7501,Z1900,Z1900⟩,(R u127 Z2862 127)⟩,⟨⟨(R u65 Z424 65),(R (R Z4941 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z6795,Z1369,Z1369⟩,(R Z2077 u120 120),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z684,(R (R Z5200 u26 26) u90 90),Z684,Z684⟩,⟨(R u127 Z1588 127),(R Z6898 u111 111),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2406,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z5683,Z943,Z943⟩,⟨(R Z1813 u107 107),(R (R Z7254 u28 28) u111 111),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u56 (R u52 Z2679 52) 56)⟩,⟨⟨(R u7 Z314 7),Z4400,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z6723,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R Z7590 u28 28),Z1937,Z1937⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z540 u76 76),(R Z5059 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z6818,Z1392,Z1392⟩,(R u106 Z2177 106),Z3351⟩,⟨⟨(R u7 Z716 7),(R (R Z5320 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,Z6941,Z1633,Z1633⟩,Z2497,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z986 52),Z5855,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u52 Z1830 52),(R Z7310 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2755⟩,⟨⟨(R u71 Z331 71),Z4528,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6750,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1974 u110 110),Z7669,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z3046 121)⟩,⟨⟨Z609,(R Z5096 u84 84),Z609,Z609⟩,⟨Z1476,(R Z6844 u28 28),Z1476,Z1476⟩,(R u12 Z2249 12),Z3424⟩,⟨⟨Z773,(R (R (R Z5354 u26 26) u90 90) u107 107),Z773,Z773⟩,⟨Z1655,Z7061,Z1655,Z1655⟩,(R u121 Z2544 121),Z3675⟩⟩,⟨⟨⟨Z194,(R (R Z4192 u26 26) u90 90),Z194,Z194⟩,⟨Z1070,Z6245,Z1070,Z1070⟩,⟨Z1859,Z7461,Z1859,Z1859⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z363 71),Z4656,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6772,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),(R Z7753 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3181 62)⟩,⟨⟨Z647,(R (R Z5158 u84 84) u107 107),Z647,Z647⟩,⟨(R u126 Z1546 126),(R Z6875 u111 111),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2310,Z3498⟩,⟨⟨(R Z810 u76 76),(R (R Z5390 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),Z7123,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2612 u116 116) u122 122),Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25832 ok25832)
