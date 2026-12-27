import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s39983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 828752500785184780) (lf 155653)) (node (lf 102266058326154) (lf 139652607492186) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535388921869) (lf 8486403096093294919738) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 738678307671015456) (lf 1007699) (lf 1007699))) (node (node (lf 147337511018500) (lf 102263641948218) (lf 7231871356900223533078) (lf 147337511018500)) (node (lf 11363716796102272647188) (lf 954875276826345512) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569875) (lf 1144024264971468872) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 1103478677137915946) (lf 2105595) (lf 2105595))) (node (node (lf 152835740327954) (lf 864774698050256920) (lf 7010528450110397169700) (lf 152835740327954)) (node (lf 69823350956087) (lf 1008900881645305900) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 1144037459110953056) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 1130525565549002822) (lf 3293463) (lf 3293463))) (node (node (lf 106113677861009) (lf 868404) (lf 1071964475802632260) (lf 106113677861009)) (node (lf 46734412161093) (lf 1117015860944044084) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 134702523580428) (lf 15503777959) (lf 15503777959)) (node (lf 3260753) (lf 7231871349203642138632) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597579) (lf 1105960) (lf 7305793435686459179020) (lf 1597579)) (node (lf 130303739125901) (lf 94561490010152) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 9371954898024021098554) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 1130514567882424352) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 123154362876000) (lf 7305793441184017317910) (lf 1302667)) (node (lf 135802505322663) (lf 1144034160575987752) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827015) (lf 9150593979034708475980) (lf 1827015) (lf 1827015)) (node (lf 140204310388959) (lf 134702523875376) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462613) (lf 8486511163792654336024) (lf 7674728330355460833316) (lf 101715094462613)) (node (lf 864796144299327646) (lf 1144014369366392884) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967070927) (lf 138001460928574) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 7305541231908302716936) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 112162668904506) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965060) (lf 837769592960401462) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 61030076604459) (lf 1103472078591655956) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 855785093397463048) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9463472261) (lf 14630871130) (lf 8781397857995132813332) (lf 9463472261)) (node (lf 909361) (lf 112155286732840) (lf 909361) (lf 909361)) (node (lf 1712209) (lf 954868681233039424) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1130507971080994852) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 10201415704) (lf 8191093047033168429088) (lf 7674638256168252833928)) (node (lf 136352328261784) (lf 981879282806980652) (lf 136352328261784) (lf 136352328261784)) (node (lf 1646745) (lf 1008922871475208276) (lf 1646745) (lf 1646745)) (node (lf 17248821441) (lf 138001461477438) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 13690830888) (lf 936849888703545382) (lf 1269787)) (node (lf 141300197744825) (lf 1144019866924613684) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821457) (lf 1103475376321282056) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 828744803935240200) (lf 3522871) (lf 3522871))) (node (node (lf 94569074278532) (lf 12885770304) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 9371846809433940754486) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 1130491477466808342) (lf 15906480301) (lf 15906480301)) (node (lf 3457383) (lf 7674737322161552801800) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134925950981) (lf 136348502523944) (lf 8781541973183208931348) (lf 40134925950981)) (node (lf 11879686289) (lf 981886979388424232) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 9372062987713613070400) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161204) (lf 1130500274633703462) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801122323) (lf 1035911484024455192) (lf 891813892027105312) (lf 46732801122323)) (node (lf 105015911211163) (lf 918828888695078956) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 8486511200076538052698) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 1103496270666399806) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 123156845821996) (lf 7674737340853250474026) (lf 14966595743)) (node (lf 5570601027) (lf 981901273039798324) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426148) (lf 1130525561388253192) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162439) (lf 7231844327605877866504) (lf 3162439) (lf 3162439))) (node (node (lf 126456052375686) (lf 126457528238156) (lf 126456052375686) (lf 126456052375686)) (node (lf 14027399305) (lf 1008906379203444790) (lf 14027399305) (lf 14027399305)) (node (lf 17248936113) (lf 1130525562327777302) (lf 17248936113) (lf 17248936113)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1161964990027153412) (lf 10201653272) (lf 6494001588452941152268) (lf 1161964990027153412)) (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 918836585276473402) (lf 59928551710733) (lf 59928551710733)) (node (lf 679987) (lf 1130494776672829472) (lf 679987) (lf 679987))) (node (node (lf 1207006484530044932) (lf 954873081225707592) (lf 7453250300183650320406) (lf 1207006484530044932)) (node (lf 34638307581975) (lf 112157300195368) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 954875277900152908) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105581) (lf 1130507971483648042) (lf 2105581) (lf 2105581))) (node (node (lf 12282175639) (lf 7822320290746845429784) (lf 7231916400593078714404) (lf 12282175639)) (node (lf 8523341883) (lf 1116987273641754668) (lf 8523341883) (lf 8523341883)) (node (lf 12839366271999406669900) (lf 9372063005305799114848) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3162395) (lf 1130525565817438282) (lf 3162395) (lf 3162395))) (node (node (lf 1008894837821472912) (lf 105565330604086) (lf 936859785516154954) (lf 1008894837821472912)) (node (lf 97926090784102505085681668) (lf 136347495727156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 1103492968776024076) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 8191102041038283653128) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 1138740) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 918828887084204072) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 9150620990736868098106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 1103512761327796256) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 94568200896536) (lf 6272613645666841002010) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1144037459110920232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 1117004865827799116) (lf 1630359) (lf 1630359)) (node (lf 9445881521099734106302) (lf 1103489672657010736) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715094462601) (lf 83569998069784) (lf 828755801064947750) (lf 101715094462601)) (node (lf 1144019321196298398) (lf 102261292744756) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587295) (lf 1130484879457419272) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 6493920521460625080328) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 12483067962) (lf 15235080355) (lf 15235080355)) (node (lf 179227241021511) (lf 7822284278442500816950) (lf 179227241021511) (lf 179227241021511)) (node (lf 109412288167125515646877738) (lf 134702523645972) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 999900281473581064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1138788) (lf 7674638249566820237332) (lf 10000375941)) (node (lf 516135) (lf 6711312424) (lf 516135) (lf 516135)) (node (lf 184724396580940) (lf 9150566950839874437184) (lf 184724396580940) (lf 184724396580940)) (node (lf 16712130791) (lf 1130512369127571492) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 83566373699608) (lf 7305658338692754096160) (lf 5570207763)) (node (lf 32439015923739) (lf 94565113954348) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711852233) (lf 9371954912317672259668) (lf 16711852233) (lf 16711852233)) (node (lf 3219847) (lf 138002266783818) (lf 3219847) (lf 3219847))) (node (node (lf 1270064576834265106) (lf 819240) (lf 7453340380972290916390) (lf 1270064576834265106)) (node (lf 106115557171361) (lf 1035937872303685684) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564843680) (lf 134702523547656) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522875) (lf 7674521149379438624776) (lf 3522875) (lf 3522875))) (node (node (lf 94569074278532) (lf 116561655005256) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 9150503894947532996662) (lf 14027399367) (lf 14027399367)) (node (lf 8523735147) (lf 1130494776001740822) (lf 8523735147) (lf 8523735147)) (node (lf 3457387) (lf 5534689831825006821388) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188989886728839172) (lf 116557292929076) (lf 6125039690877872898070) (lf 1188989886728839172)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 954873079279550536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039993) (lf 1130507971215212582) (lf 2039993) (lf 2039993))) (node (node (lf 10182981044251920580612) (lf 7084369463003828371480) (lf 1071957877122252832) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 9371864818334892130348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 1035947767908565082) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 1130534361105285182) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 136350985551916) (lf 936849889374634032) (lf 12819095703)) (node (lf 14161584323) (lf 116555346772020) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1130484879725854732) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8781370829800298774536) (lf 3342663) (lf 3342663))) (node (node (lf 26940786647049) (lf 119860995244116) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486237360156401730) (lf 100062672486454) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 15906513073) (lf 1130493676758532122) (lf 15906513073) (lf 15906513073)) (node (lf 3187075) (lf 6124994649384040972300) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 954846692946640920) (lf 7674593209172499939340) (lf 1335429)) (node (lf 11068532859376786292772) (lf 16643981412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 954865382698156090) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007267) (lf 101165808132128) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 116557293060180) (lf 7674638250666331865110) (lf 774698310208405636)) (node (lf 101717107957927) (lf 116555346772008) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 9371900864724097204300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1941693) (lf 909820591069544490) (lf 1941693) (lf 1941693))) (node (node (lf 1253401) (lf 918817893578801176) (lf 855785095276511268) (lf 1253401)) (node (lf 140200686117051) (lf 1144008871808679980) (lf 140200686117051) (lf 140200686117051)) (node (lf 192422991364191) (lf 139646433312868) (lf 192422991364191) (lf 192422991364191)) (node (lf 3326235) (lf 1130534362313244752) (lf 3326235) (lf 3326235))) (node (node (lf 1008911880453030032) (lf 119858981978166) (lf 7674755369545411149892) (lf 1008911880453030032)) (node (lf 117111747322053) (lf 136347495776308) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999689) (lf 1130525561656688652) (lf 16711999689) (lf 16711999689)) (node (lf 3539285) (lf 7305676339897124077576) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 828750302298767380) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 94564711235624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 9150485886046581620800) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 1103475378200330276) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 105563317338136) (lf 7453250302382673575962) (lf 11879456909)) (node (lf 136902151184567) (lf 136347495776296) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843413) (lf 1117004865827848268) (lf 1843413) (lf 1843413)) (node (lf 17249067257) (lf 1103492971191943216) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715094446217) (lf 1116976278525526040) (lf 7231916401692590342182) (lf 101715094446217)) (node (lf 175926223028256) (lf 900825483422728244) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 1130488177992351752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 7674512142180183867400) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 864791191127326774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742797) (lf 1130507970007253012) (lf 7315742797) (lf 7315742797)) (node (lf 3539297) (lf 7674701293364533772296) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 891813891221798932) (lf 13221666949)) (node (lf 1450033) (lf 139646432870440) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9371954901322555981888) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 936838890701586468) (lf 2089207) (lf 2089207))) (node (node (lf 12013707411) (lf 83569594925080) (lf 7231889376796291186720) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 7822239236948668891180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101141145) (lf 1144030862041186388) (lf 15101141145) (lf 15101141145)) (node (lf 3326211) (lf 138003608961118) (lf 3326211) (lf 3326211))) (node (node (lf 837756402512576650) (lf 11543150636) (lf 7674737338654227218470) (lf 837756402512576650)) (node (lf 9445602264933595545776) (lf 954875276826345524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806339) (lf 1103489669972656136) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 6125012661583527231496) (lf 3440961) (lf 3440961))) (node (node (lf 3691323431) (lf 126457259802696) (lf 3691323431) (lf 3691323431)) (node (lf 14027399365) (lf 8486457137089800208438) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 134702523662358) (lf 17114718415) (lf 17114718415)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 9328951348) (lf 7674566193072293806102) (lf 900799099506311300)) (node (lf 12550856883) (lf 1144019866924613672) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 9150566955237920948296) (lf 1745107) (lf 1745107)) (node (lf 1007707) (lf 1103492970520854566) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 9371765728147973521432) (lf 7674737335355692335136) (lf 954846693886673028)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1035947768177016922) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 1130517868833275972) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 12885426228) (lf 8781532981377116962864) (lf 1318945)) (node (lf 15235342531) (lf 119853479051316) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 1103469879031496716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 7231862342004387381256) (lf 3195211) (lf 3195211))) (node (node (lf 3959791659) (lf 14227947604) (lf 3959791659) (lf 3959791659)) (node (lf 120410282221763) (lf 1144014369366818870) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248690353) (lf 138001058578458) (lf 17248690353) (lf 17248690353)) (node (lf 3416479) (lf 6051225687487578062860) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 1035911486239457304) (lf 855785093665898508) (lf 1335431)) (node (lf 97318390292621) (lf 139653412798566) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 981886980462428218) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 1103486373048336416) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1008926172627337306) (lf 936849887629803542) (lf 1187979)) (node (lf 105015642841255) (lf 119853479051304) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 9150566957436944203852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529118) (lf 1130517867088445482) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619751945) (lf 9371900836136794882072) (lf 936849888569327652) (lf 18143619751945)) (node (lf 105015911309471) (lf 1008906378532012084) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 137998776573974) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 5903588682303826657288) (lf 3277089) (lf 3277089))) (node (node (lf 6644080675) (lf 136351656640566) (lf 6644080675) (lf 6644080675)) (node (lf 7822338331541218279556) (lf 7527109351664846848054) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030211084331) (lf 1130485979774369812) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473755) (lf 7010555456314998652936) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 828753600833699860) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1144008871808172072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 9150503900445091135552) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 134702523777060) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 119856968712216) (lf 6493992592248802672672) (lf 14026940553)) (node (lf 136352328261814) (lf 837764092583641132) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843401) (lf 981901273710936148) (lf 1843401) (lf 1843401)) (node (lf 2105593) (lf 1130525564072607792) (lf 2105593) (lf 2105593))) (node (node (lf 10805780617) (lf 12214255656) (lf 855785095410728998) (lf 10805780617)) (node (lf 106115691421873) (lf 1008911876090232884) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401323032608) (lf 738665113934135304) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522869) (lf 6051207670890045292552) (lf 3522869) (lf 3522869))) (node (node (lf 55528357437477) (lf 119859653066816) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 900819987743703094) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 1103503964429336596) (lf 7315497005) (lf 7315497005)) (node (lf 3457381) (lf 7674728314962298044424) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 9060122664) (lf 7231979442191768993812) (lf 1237127)) (node (lf 35737416605737) (lf 1035927976698888232) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432137) (lf 1144019866924908608) (lf 14027432137) (lf 14027432137)) (node (lf 2023607) (lf 1130534359360454692) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 900803493190074392) (lf 7231916398394055458848) (lf 12013756563)) (node (lf 103916399648923) (lf 837764095804915756) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 1117009263874359380) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 1130511271360757822) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 109962706092076) (lf 909828291207708714) (lf 8043618172539877081226)) (node (lf 9445602263833815416992) (lf 1035940071326974004) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 126459072495778) (lf 1103492968507588616) (lf 126459072495778) (lf 126459072495778)) (node (lf 3178821) (lf 6051252706886319079432) (lf 3178821) (lf 3178821))) (node (node (lf 127005875298467) (lf 116561923440716) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 981884781036519478) (lf 13490495625) (lf 13490495625)) (node (lf 16040960177) (lf 1103490770423824406) (lf 16040960177) (lf 16040960177)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 1035927978913873974) (lf 828752501456273430) (lf 1269899)) (node (lf 12550824083) (lf 1035937872303685672) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 1117002666804543560) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 1103503965637296166) (lf 2056379) (lf 2056379))) (node (node (lf 30238247673875) (lf 9371783742546483036184) (lf 7305658340891777351716) (lf 30238247673875)) (node (lf 35738356244535) (lf 8486484153190006341676) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020317460381850) (lf 1144034160576118874) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 1103492972668338246) (lf 3162391) (lf 3162391))) (node (node (lf 158336117375009) (lf 14630469684) (lf 999903583229689918) (lf 158336117375009)) (node (lf 1613893) (lf 1144034160575987764) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130494775330652172) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 6272640657369000624136) (lf 3490125) (lf 3490125))) (node (node (lf 102815948431523) (lf 14630551642) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 864793389747929146) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 1130514567479771162) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 7305631306099873546252) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 7674584201973245181964) (lf 286725)) (node (lf 1417261) (lf 15033204832) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 9371846811632964010042) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007667) (lf 1103472079396962336) (lf 1007667) (lf 1007667))) (node (node (lf 147339658502148) (lf 1116994971498381370) (lf 7305658333195195957270) (lf 147339658502148)) (node (lf 1387172460461588500) (lf 981896874993221672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 1130500274902138922) (lf 2056429) (lf 2056429))) (node (node (lf 87421443301523) (lf 864774698452910104) (lf 7453250307880231714852) (lf 87421443301523)) (node (lf 8523358271) (lf 9150593961442522431532) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 9150621011627589025888) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 1103512763877933126) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454617) (lf 16643981364) (lf 936857586492899398) (lf 123708011454617)) (node (lf 55530505183301) (lf 1144037459110920244) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 1130507969470382092) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 7305658325498614562824) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 11543830572) (lf 7674737324360576057356) (lf 1335443)) (node (lf 103915728511141) (lf 819749693805658152) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 102261695742010) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 1103496268653133856) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 1117015862219309152) (lf 7674728322658879438870) (lf 1695883)) (node (lf 7010591510958326464662) (lf 123152013983784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 9371954907919625748556) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 138001058758704) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10268893333) (lf 1008889886529028120) (lf 8781532974780047196196) (lf 10268893333)) (node (lf 1144019871287689398) (lf 900822184887795764) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 17114587355) (lf 1103458883646619656) (lf 17114587355) (lf 17114587355)) (node (lf 3457321) (lf 7453115184498247565320) (lf 3457321) (lf 3457321))) (node (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 837769593363054646) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 1103473178103300116) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 882806691161735176) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 7453250299084138692628) (lf 10000343173)) (node (lf 352295) (lf 116553870114856) (lf 352295) (lf 352295)) (node (lf 53331750395977) (lf 9150539929242110165056) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 1103489671851704356) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 136349643374616) (lf 6494001599448057430048) (lf 1204243)) (node (lf 1531963) (lf 1008900880973856812) (lf 1531963) (lf 1531963)) (node (lf 2039961) (lf 8486511196778003169364) (lf 2039961) (lf 2039961)) (node (lf 3162371) (lf 134703329247300) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 14227767336) (lf 999900283486847014) (lf 50031738707987)) (node (lf 106115691323553) (lf 918844280247222324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 1130496974085505032) (lf 15101206689) (lf 15101206689)) (node (lf 3359035) (lf 7231799291609604079624) (lf 3359035) (lf 3359035))) (node (node (lf 11544076450) (lf 136352327729216) (lf 11544076450) (lf 11544076450)) (node (lf 13490512069) (lf 7822338321638029361206) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1103472078725873686) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 8781541966586139164680) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926082057) (lf 136348770959400) (lf 8781587009179482718228) (lf 40134926082057)) (node (lf 12953460881) (lf 102261292744744) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 7822338331533634011208) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924212) (lf 134702523793446) (lf 25233924212) (lf 25233924212))) (node (node (lf 46732801155093) (lf 83569997676568) (lf 909828290536620064) (lf 46732801155093)) (node (lf 102816351084699) (lf 8486421102795223040044) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 1008926170412744794) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 1130517868430622782) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 11543543852) (lf 7674755355251759988778) (lf 10671579287)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 1103512759717183496) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211591) (lf 7305631303900850290696) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663461) (lf 13691076684) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646729) (lf 9150593966940080570422) (lf 1646729) (lf 1646729)) (node (lf 16040730801) (lf 1103512760656707606) (lf 16040730801) (lf 16040730801)) (node (lf 3473785) (lf 8191020978444014092300) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 10201686040) (lf 828753600296828940) (lf 1106053)) (node (lf 59926403964965) (lf 139653010145376) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132727140421) (lf 918836585679126586) (lf 51132727140421) (lf 51132727140421)) (node (lf 111830139851395718072385586) (lf 1103475377931894816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112709673787525) (lf 109960223342664) (lf 828759098526138390) (lf 112709673787525)) (node (lf 65425170161687) (lf 1117004865827602472) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544308438262509879364) (lf 8486457149184428113996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105533) (lf 1103489672254357546) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 900803495069286424) (lf 7305703376888051138596) (lf 12282159251)) (node (lf 8523341879) (lf 1144008871808630828) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1117019159478976612) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 1130534361910591562) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079192) (lf 109963377180726) (lf 7305793463174249873470) (lf 1008911880453079192)) (node (lf 97926681079912863791333380) (lf 139646433263668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1130514566540247052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 8781397851398063046664) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 12214919222) (lf 8191029990041315360788) (lf 1089541)) (node (lf 103915460010125) (lf 954857684640038952) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 1116994970223198266) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 1130534359092019232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927828394321723526) (lf 10200973336) (lf 828750302701420570) (lf 927828394321723526)) (node (lf 9076653869361651826838) (lf 126450683117608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 1144026463994675276) (lf 2023575) (lf 2023575)) (node (lf 9445881521099733975230) (lf 1130511270421233712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268893321) (lf 1116976278525476888) (lf 7453250308979743342630) (lf 10268893321)) (node (lf 1581121) (lf 102261695397940) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 1103464381204840456) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522863) (lf 828743704423596040) (lf 3522863) (lf 3522863))) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 179227241013314) (lf 8043645207327418089526) (lf 179227241013314) (lf 179227241013314)) (node (lf 109412288176132714901618730) (lf 101165002874900) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 1071957875511640072) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 8781442893991406600212) (lf 11074117765)) (node (lf 909351) (lf 126450682724392) (lf 909351) (lf 909351)) (node (lf 184724396580936) (lf 9371927879724791709760) (lf 184724396580936) (lf 184724396580936)) (node (lf 2040055) (lf 1103492970386636836) (lf 2040055) (lf 2040055))) (node (node (lf 1812127763) (lf 819738698689347608) (lf 7453232291282698944544) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 1116987273641361452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14295834777) (lf 1035944469373681748) (lf 14295834777) (lf 14295834777)) (node (lf 3227907) (lf 134704134553680) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 868392) (lf 8781505954281794551846) (lf 120407194820755)) (node (lf 106115288670369) (lf 109958276907060) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 138001058430984) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935))) (node (node (lf 11544076420) (lf 119860189937736) (lf 11544076420) (lf 11544076420)) (node (lf 1646791) (lf 9371864823832450269238) (lf 1646791) (lf 1646791)) (node (lf 8523735143) (lf 1103475377260806166) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 5682263784414951669772) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1188989886728962057) (lf 116557561364532) (lf 6493974572352735019030) (lf 1188989886728962057)) (node (lf 3959857203) (lf 105559827677224) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 1103489671985922086) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 7822239225953552613400) (lf 7305793446681575456800) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 954857685714108460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 119853881786458) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 1103490773510832196) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 139649520484396) (lf 1071957878195994672) (lf 14966579351)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1103464381473275916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 6125057697579801018376) (lf 3457353) (lf 3457353))) (node (node (lf 1333091880732508196) (lf 123159530176596) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1486246156249423938) (lf 1116992771199893558) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2105553) (lf 1130494776270176282) (lf 2105553) (lf 2105553)) (node (lf 3219847) (lf 6493929530858903093260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 981868290710913048) (lf 828755799320117260) (lf 1597573)) (node (lf 11068532859376786243596) (lf 17046683748) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 9371900854828492554298) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 134702523744288) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 1035944471588290644) (lf 855785094336987158) (lf 918813498284261508)) (node (lf 105015777091751) (lf 1117009263874179112) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 8265123241897275113548) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058959936815292) (lf 909820591472197674) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619768341) (lf 918817893981454360) (lf 882806693040783396) (lf 18143619768341)) (node (lf 106115691372703) (lf 9372062976718496792620) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 1144050653250650212) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 1130534363252768862) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 139646433312820) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040009) (lf 1103512759985618956) (lf 2040009) (lf 2040009)) (node (lf 3359067) (lf 7453250292487068925960) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 12886040640) (lf 7305631310497920057364) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1035922479140667432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 918839883811356736) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 1130496975964553252) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 109961363914776) (lf 891813891624452122) (lf 14026940557)) (node (lf 136901614297241) (lf 139646433312808) (lf 136901614297241) (lf 136901614297241)) (node (lf 1745097) (lf 1144026463994724428) (lf 1745097) (lf 1745097)) (node (lf 2105599) (lf 1130514568956166192) (lf 2105599) (lf 2105599))) (node (node (lf 10268876937) (lf 1143997876692402200) (lf 7305703377987562766374) (lf 10268876937)) (node (lf 1441187619047604256) (lf 918839882200645684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332555735073) (lf 1103469878763061256) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 8781316786604770230280) (lf 3424565) (lf 3424565))) (node (node (lf 29139809902627) (lf 109964048269376) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646665) (lf 9150449851752004452406) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 882786899080019988) (lf 7315742765) (lf 7315742765)) (node (lf 3375461) (lf 8191210127429340741640) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 936849887495585812) (lf 13221798021)) (node (lf 3288703017) (lf 900819985864507432) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 1035933474257403968) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 1130517866685792292) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 83569997578264) (lf 7305676353091263610912) (lf 14161191059)) (node (lf 105016045559987) (lf 819749696892747820) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711950489) (lf 1035944469642133588) (lf 16711950489) (lf 16711950489)) (node (lf 3416479) (lf 134706147819630) (lf 3416479) (lf 3416479))) (node (node (lf 981871590588432522) (lf 100067101294636) (lf 8781559997477323096102) (lf 981871590588432522)) (node (lf 9445602264933595545760) (lf 981896874993221684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 1130511267736879112) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7231817306008113594376) (lf 3506497) (lf 3506497))) (node (node (lf 56628540153895) (lf 13422641224) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 954863183674900534) (lf 14027399365) (lf 14027399365)) (node (lf 140203773452495) (lf 1103486372377247766) (lf 140203773452495) (lf 140203773452495)) (node (lf 3359091) (lf 6272559594774731063308) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900803497552822404) (lf 126452897726516) (lf 6125057705276382412822) (lf 900803497552822404)) (node (lf 12282388643) (lf 918844280247222312) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 9371927884122838220872) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 1130514568285077542) (lf 1007675) (lf 1007675))) (node (node (lf 116558232961156) (lf 7084387477402337886232) (lf 6272640672762163413028) (lf 116558232961156)) (node (lf 12953559213) (lf 9371900847131911159852) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868874) (lf 9150621008329054142554) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178773) (lf 1103503967650562116) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 13422362676) (lf 7674737344151785357360) (lf 53330676293657)) (node (lf 14161633475) (lf 1035947767908483124) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 1130491476795719692) (lf 16040911075) (lf 16040911075)) (node (lf 3342667) (lf 7305649318299359805448) (lf 3342667) (lf 3342667))) (node (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 9372062982216054931510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153052362329948336) (lf 1130507970409906202) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 3441021) (lf 6051252709085342334988) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 83571944275992) (lf 882806691430170636) (lf 1597575)) (node (lf 103915460059301) (lf 16643981418) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 9371927876426256826426) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130507970812559392) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 119856096428122) (lf 999900282413105174) (lf 1187975)) (node (lf 105015642841239) (lf 1035947767908483112) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827027) (lf 9371927886321861476428) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 1130525563669954602) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261025489527685140) (lf 981868288362102808) (lf 999900283352629284) (lf 1261025489527685140)) (node (lf 140200551866551) (lf 100062269456436) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114603743) (lf 137999045009434) (lf 17114603743) (lf 17114603743)) (node (lf 3326241) (lf 6124949611188743929864) (lf 3326241) (lf 3326241))) (node (node (lf 2886000675) (lf 139650191573046) (lf 2886000675) (lf 2886000675)) (node (lf 918844288368394372) (lf 7822257256844736544822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930565173291) (lf 1130488178797658132) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490139) (lf 7231916385199915925512) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 13691347020) (lf 7305658332095684329492) (lf 2483200005)) (node (lf 401451) (lf 100059182432296) (lf 401451) (lf 401451)) (node (lf 14966972615) (lf 9371864829330008408128) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 101166076616740) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 123155503644696) (lf 828752502127362080) (lf 11879587985)) (node (lf 1116998273120780440) (lf 864785690750517292) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040033) (lf 8486484175180238897236) (lf 2040033) (lf 2040033)) (node (lf 17249018049) (lf 1103512762401538096) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458905) (lf 12482723880) (lf 882806693175001126) (lf 12416458905)) (node (lf 106115691421857) (lf 105559827677236) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321425) (lf 1130493675550572552) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 6124994647185017716744) (lf 3359031) (lf 3359031))) (node (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 8486403093894271664182) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429720636300764741676) (lf 1130534358286712852) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3506533) (lf 8191237149027105013768) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 9328558120) (lf 7305793440084505690132) (lf 1368199)) (node (lf 1369129474381414440) (lf 1116992771199516712) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206733) (lf 9150620994035402981440) (lf 15101206733) (lf 15101206733)) (node (lf 2039929) (lf 1103475378334548006) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 954846689523826712) (lf 7305703374689027883040) (lf 14161240211)) (node (lf 103916399583387) (lf 7822284272944942678060) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 1144030862041235540) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 1103490773108179006) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 112161729380396) (lf 936849888971980842) (lf 10805829787)) (node (lf 1597507) (lf 112157300195380) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 1130514566271811592) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 6125039683181291503624) (lf 3195205) (lf 3195205))) (node (node (lf 100066766635142) (lf 119860458373196) (lf 100066766635142) (lf 100066766635142)) (node (lf 13490495625) (lf 981884781439172662) (lf 13490495625) (lf 13490495625)) (node (lf 2105583) (lf 1130514567211335702) (lf 2105583) (lf 2105583)) (node (lf 3375481) (lf 7231790286609372577804) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1400971) (lf 100064618692662) (lf 7674584207470803320854) (lf 1400971)) (node (lf 837769598262853778) (lf 109958276907048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 1144024264971419720) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 1130525563401519142) (lf 1007725) (lf 1007725))) (node (node (lf 1252030384833749010) (lf 7379562404179991855128) (lf 7674593222366639472676) (lf 1252030384833749010)) (node (lf 4362592315) (lf 981879283881033772) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956382669815962) (lf 9372063002007264231514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 1130514570432561222) (lf 3211543) (lf 3211543))) (node (node (lf 1297089473536073752) (lf 15033172020) (lf 891820490707484740) (lf 1297089473536073752)) (node (lf 42336097181763) (lf 123152013983796) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040911047) (lf 1103475376589717516) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 6494001586253917896712) (lf 3178833) (lf 3178833))) (node (node (lf 94569476931722) (lf 126458467762266) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 864793390150582330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 1130517866014703642) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 7453205258689818394636) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 8191093036038052151308) (lf 548869)) (node (lf 26941055131685) (lf 126458870415456) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 7822338323837052616762) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1130493677161185312) (lf 811091) (lf 811091))) (node (node (lf 1207006484530044932) (lf 918839886160166976) (lf 7453232285785140805654) (lf 1207006484530044932)) (node (lf 1499191) (lf 112156897542184) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 8043735291414593568844) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056381) (lf 134702523826218) (lf 2056381) (lf 2056381))) (node (node (lf 100615582834835) (lf 9371810764144247308312) (lf 828759099465662500) (lf 100615582834835)) (node (lf 4228341815) (lf 1035922479141126188) (lf 4228341815) (lf 4228341815)) (node (lf 6510321741) (lf 1117015860944126048) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 1130534361642156102) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454609) (lf 17046683700) (lf 999907981276201030) (lf 123708011454609)) (node (lf 55531042054213) (lf 126450683117620) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1103489670241091596) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277139) (lf 7453232278088559411208) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597587) (lf 11543863340) (lf 828744804740546580) (lf 1597587)) (node (lf 97318390243469) (lf 837764092583575592) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1116994970223149114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 1130517866417356832) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 136348770959466) (lf 7674737329858134196246) (lf 1302663)) (node (lf 9076653869361651925158) (lf 123152416636968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 1035940071327170636) (lf 1826967) (lf 1826967)) (node (lf 140203773386943) (lf 1103486374122078256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929289) (lf 9150593950447406153752) (lf 7674737337554715590692) (lf 88520954929289)) (node (lf 1144019871287689374) (lf 981886979388424244) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14967070879) (lf 1130480481410842632) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 7674476113383164837896) (lf 3522857) (lf 3522857))) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (node (lf 179225227747394) (lf 9150422830154240180278) (lf 179225227747394) (lf 179225227747394)) (node (lf 109412288176133265261609002) (lf 1130494775867523092) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 891813890416492552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 15033524320) (lf 828759098391920660) (lf 11074084997)) (node (lf 516139) (lf 119852807651368) (lf 516139) (lf 516139)) (node (lf 1513262256791060552) (lf 981890278594658368) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986798647) (lf 1103490771363348516) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 139648178307096) (lf 828753601639006240) (lf 1543675923)) (node (lf 34638576115755) (lf 94564711301164) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101239497) (lf 1008922871877861460) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 134703463465030) (lf 3187075) (lf 3187075))) (node (node (lf 155035032051730) (lf 14630469672) (lf 1071957877524906022) (lf 155035032051730)) (node (lf 141300197744801) (lf 954873077803057204) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821409) (lf 1103478674856214536) (lf 17248821409) (lf 17248821409)) (node (lf 3391803) (lf 7305586267904576503816) (lf 3391803) (lf 3391803))) (node (node (lf 94569074278532) (lf 139650862661696) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 918834386253217846) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 1130493676490096662) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 8781587002582412951560) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1188972293469052932) (lf 1116987274916986924) (lf 6051225692985136201750) (lf 1188972293469052932)) (node (lf 105564995944592) (lf 102261695397928) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027399313) (lf 9150503904843137646664) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 138001058676774) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122309) (lf 1143997876691959832) (lf 936849888300892192) (lf 46732801122309)) (node (lf 9224227824150620029098) (lf 918828889097732140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 1103503967247908926) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 126455380754476) (lf 882806693846089776) (lf 12819095707)) (node (lf 13356277955) (lf 116554944118836) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1130534357481406472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 7453205256490795139080) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 136353133035596) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 1941713) (lf 1130534358420930582) (lf 1941713) (lf 1941713)) (node (lf 3506553) (lf 8781316788803793485836) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 83571943735320) (lf 7231871351402665394188) (lf 1138821)) (node (lf 26941055082509) (lf 15435874404) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 9150503897146556252218) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023669) (lf 1130496975696117792) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 109960491778120) (lf 7231916392896497319958) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 1008922871206674472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879316) (lf 954875278302806092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007277) (lf 1103490771766001706) (lf 2007277) (lf 2007277))) (node (node (lf 12282224791) (lf 9150485864056349065240) (lf 7453277329477995986980) (lf 12282224791)) (node (lf 106115691405495) (lf 1035922479409578028) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 1144040757645852772) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 1130525566220091472) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079184) (lf 112162400469046) (lf 7674728344649111994430) (lf 1008911880453079184)) (node (lf 112713432342723) (lf 126450951569460) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040039) (lf 1103496267310956556) (lf 2040039) (lf 2040039)) (node (lf 3473749) (lf 6494019600652427411464) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 6051225691885624573972) (lf 872488965)) (node (lf 130303739076749) (lf 981879282806915112) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1144016568390074426) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 1103473179177041956) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 100065759117336) (lf 828752501724708890) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 136347495727144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966907031) (lf 1035940071595622476) (lf 14966907031) (lf 14966907031)) (node (lf 9445881521099197104318) (lf 1103490772168654896) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416393367) (lf 1143997876692353048) (lf 8781415882289246978086) (lf 12416393367)) (node (lf 35738356162593) (lf 1116994970222805044) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 7231790284410349322248) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 12483117114) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 8265006136212335362102) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941613) (lf 138001058529300) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 7231979435594699227144) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 1106026) (lf 855785094202769428) (lf 13221601413)) (node (lf 909375) (lf 7113965608) (lf 909375) (lf 909375)) (node (lf 123709085573325) (lf 1008911876358930496) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 1130514568150859812) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 900803493189976088) (lf 7674593220167616217120) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1144008871808237612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711852185) (lf 116555346903124) (lf 16711852185) (lf 16711852185)) (node (lf 3252619) (lf 138002669437008) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 16643981352) (lf 7305793449980110340134) (lf 120409073901723)) (node (lf 141300197695665) (lf 1117002666804314164) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 1103486371437723656) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 8781325793804024987656) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8043735279319965663286) (lf 13490512009) (lf 13490512009)) (node (lf 17114718439) (lf 1130496975025029142) (lf 17114718439) (lf 17114718439)) (node (lf 3244397) (lf 5903624713299868942348) (lf 3244397) (lf 3244397)))) (node (node (node (lf 684626317392527492) (lf 119856096297012) (lf 828750302432985110) (lf 684626317392527492)) (node (lf 3557187603) (lf 105560230330408) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 981894676641169480) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 1103490771497566246) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 8264961083723387158552) (lf 7674728328156437577760) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 8486457131592242069548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 1117012562409193562) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 1103492972534120516) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 12214255668) (lf 7305766433879904206896) (lf 14966841503)) (node (lf 13624729795) (lf 1144030862041055284) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 1130485979237498892) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 6272631650169745866760) (lf 3490121) (lf 3490121))) (node (node (lf 1333091880732491784) (lf 14227898452) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 113813212455107) (lf 1144014369366769718) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105521) (lf 1130496975293464602) (lf 2105521) (lf 2105521)) (node (lf 3375485) (lf 7674521151578461880332) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 1008889888475185176) (lf 7453250294686092181516) (lf 1138823)) (node (lf 97318390292645) (lf 15435907174) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 981886980059775034) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 101165808181280) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 116557293109332) (lf 882806692101259286) (lf 7527046280383705464964)) (node (lf 105015777091735) (lf 1144030862041055272) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 981896875664425036) (lf 14295916741) (lf 14295916741)) (node (lf 2089087) (lf 1130514568553513002) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 9150503878454858579992) (lf 891813892295540772) (lf 13745439023113)) (node (lf 140200686117047) (lf 837769590141796404) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 1144040757645885542) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 5460866824533992112136) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 12214632502) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1144050653250650164) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644882632) (lf 1130534357749841932) (lf 16644882632) (lf 16644882632)) (node (lf 3391835) (lf 7674611221371986198536) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 828752501322055700) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 94565113888808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 8486421113790339317824) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 1103478676735262756) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 112160387203096) (lf 7674737332057157451802) (lf 10805715081)) (node (lf 136902151184537) (lf 1144050653250650152) (lf 136902151184537) (lf 136902151184537)) (node (lf 2040021) (lf 9372062994310682837068) (lf 2040021) (lf 2040021)) (node (lf 17249067233) (lf 1103496269726875696) (lf 17249067233) (lf 17249067233))) (node (node (lf 12416393365) (lf 11543085096) (lf 7453277330577507614758) (lf 12416393365)) (node (lf 175926222913568) (lf 954868679756480564) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348688) (lf 1130491476527284232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473717) (lf 5682272789415183171592) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 112163071557696) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 9371810780636921724982) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693645) (lf 1103490770289606676) (lf 7315693645) (lf 7315693645)) (node (lf 3391845) (lf 7305793433487435923464) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 17046757502) (lf 999900282278887444) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 918834384642424872) (lf 4362477613) (lf 4362477613)) (node (lf 15101206735) (lf 105560230625344) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 1130525563267301412) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 774702702281457688) (lf 7453250305681208459296) (lf 10403111059)) (node (lf 105016045559979) (lf 9150404810258172526636) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867118911640) (lf 9150621005030519259220) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3449251) (lf 138004682702958) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621706) (lf 102266124582956) (lf 828759099868315690) (lf 981886983952621706)) (node (lf 9445602264933595480224) (lf 1008918473160097844) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1103490769484300296) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 7453178234893030866952) (lf 3522881) (lf 3522881))) (node (node (lf 3691307043) (lf 136352864600136) (lf 3691307043) (lf 3691307043)) (node (lf 114912455598217) (lf 9150539923744552026166) (lf 114912455598217) (lf 114912455598217)) (node (lf 139654017630414) (lf 1130507970141470742) (lf 139654017630414) (lf 139654017630414)) (node (lf 3391859) (lf 6493920523659648335884) (lf 3391859) (lf 3391859)))) (node (node (node (lf 900803498022609030) (lf 136348502523956) (lf 6272631657866327261206) (lf 900803498022609030)) (node (lf 12282388627) (lf 954873077803057192) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 9150593976835685220424) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 1103496269055787046) (lf 2089211) (lf 2089211))) (node (node (lf 116558434312324) (lf 837753100285984792) (lf 828753601907441700) (lf 116558434312324)) (node (lf 105565801365676) (lf 8265123224305089069100) (lf 105565801365676) (lf 105565801365676)) (node (lf 1126021967331868826) (lf 9371981937213971415130) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195157) (lf 1130525565414785092) (lf 3195157) (lf 3195157))) (node (node (lf 158333969637400) (lf 13690830900) (lf 891817192172601406) (lf 158333969637400)) (node (lf 15235375299) (lf 119853881704500) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 1103472078054785036) (lf 15504007367) (lf 15504007367)) (node (lf 3391821) (lf 7453223270889304653832) (lf 3391821) (lf 3391821))) (node (node (lf 3959775267) (lf 139652204838996) (lf 3959775267) (lf 3959775267)) (node (lf 927853687049044106) (lf 7822284280641524072506) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958515) (lf 1130511268944838682) (lf 958515) (lf 958515)) (node (lf 3473789) (lf 6125039685380314759180) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 1116976279532273688) (lf 909828289194442764) (lf 1204363)) (node (lf 95119232770189) (lf 17046683754) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1008908577824047162) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 1103490771094913056) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1144034161448697946) (lf 1071957876451164182) (lf 1302673)) (node (lf 100617327796375) (lf 119853881704488) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728711) (lf 1008918473428697164) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902398014) (lf 1103512761998884906) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261025489527668744) (lf 981868288764755992) (lf 1071957877390688292) (lf 1261025489527668744)) (node (lf 140200551866527) (lf 1035927976698888244) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 137999716098084) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 6493884492663606050824) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 8043618185729653817398) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930564976683) (lf 1103469879568367636) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342685) (lf 7305703361494888349704) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 7453232284685629177876) (lf 4630683653)) (node (lf 401447) (lf 102258474123304) (lf 401447) (lf 401447)) (node (lf 16040714439) (lf 954868680830386240) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 138001058660388) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 10201366552) (lf 7305649331493499338784) (lf 14027071633)) (node (lf 136351858475160) (lf 918828887084269612) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843353) (lf 9150566961834990714964) (lf 1843353) (lf 1843353)) (node (lf 2105569) (lf 1130534360165761072) (lf 2105569) (lf 2105569))) (node (node (lf 12416393353) (lf 12885426216) (lf 891813892429758502) (lf 12416393353)) (node (lf 106115691389105) (lf 105560230330420) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321377) (lf 1103473177297993736) (lf 15101321377) (lf 15101321377)) (node (lf 3408183) (lf 6272568599774962565128) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 12885721152) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142154308) (lf 900819988146356278) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1941709) (lf 1130488178931875862) (lf 1941709) (lf 1941709)) (node (lf 3539301) (lf 8781532959386884407304) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 116557292929064) (lf 7674728321559367811092) (lf 1630343)) (node (lf 106114751766673) (lf 900822184887795752) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 1116998268758081600) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 1130496976098770982) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 1008889885857579032) (lf 855785095008075808) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 864785693166534700) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 9372062998708729348180) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 1130512370872401982) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 116559775957036) (lf 7453340383171314171946) (lf 10805829783)) (node (lf 4765294659) (lf 1117004865827602484) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 1103496267042521096) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227973) (lf 6493974564656153624584) (lf 3227973) (lf 3227973))) (node (node (lf 126455045701766) (lf 123158993305676) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712329) (lf 9150566945342316298294) (lf 1712329) (lf 1712329)) (node (lf 1958097) (lf 1103496267982045206) (lf 1958097) (lf 1958097)) (node (lf 3408249) (lf 7305577262904345001996) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1663115) (lf 981886982677020730) (lf 6494001593950499291158) (lf 1663115)) (node (lf 1387172460461703204) (lf 1117002666804314152) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728659) (lf 1035937872572366920) (lf 1728659) (lf 1728659)) (node (lf 893021) (lf 1103512761730449446) (lf 893021) (lf 893021))) (node (node (lf 152833727062034) (lf 7822284261949826400280) (lf 6494019616045590200356) (lf 152833727062034)) (node (lf 69823350956091) (lf 9150566939844758159404) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321755) (lf 123152416669792) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 1103496271203270726) (lf 3227927) (lf 3227927))) (node (node (lf 106113677910169) (lf 819252) (lf 909834889216999492) (lf 106113677910169)) (node (lf 46734143692867) (lf 1035951066443415604) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911015) (lf 1103478675124649996) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 828753600028393480) (lf 3211601) (lf 3211601))) (node (node (lf 102266125508746) (lf 14630600794) (lf 102266125508746) (lf 102266125508746)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1130525562596212762) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 6125057699778824273932) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548883) (lf 3539327) (lf 8781388846397831544844) (lf 548883)) (node (lf 26941055131661) (lf 15033253984) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458688525) (lf 8043699252721969889338) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 1103473178908606496) (lf 811059) (lf 811059))) (node (node (lf 147339658756109) (lf 105562176782400) (lf 7674593214670058078230) (lf 147339658756109)) (node (lf 34638307680279) (lf 1035940071326973992) (lf 34638307680279) (lf 34638307680279)) (node (lf 51132995624981) (lf 8265096220299510841420) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105589) (lf 138001058709546) (lf 2105589) (lf 2105589))) (node (node (lf 10268893331) (lf 7527172385566955733016) (lf 7010555471708161441828) (lf 10268893331)) (node (lf 69823216705591) (lf 94565114347564) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1144037459111002208) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 1130517869235929162) (lf 3522841) (lf 3522841))) (node (node (lf 864779649745617040) (lf 102266795671606) (lf 1071965575314260038) (lf 864779649745617040)) (node (lf 55531042086981) (lf 7114358836) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1103490769752735756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 7674593206973476683784) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 1105972) (lf 7305586274501646270484) (lf 1597603)) (node (lf 103915728511117) (lf 864785690750451752) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 1144016568390025274) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 1130525562998865952) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 10200875032) (lf 6051252716781923729434) (lf 1695879)) (node (lf 9076653869361651925142) (lf 1117015860944044072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 112157300392012) (lf 2023623) (lf 2023623)) (node (lf 9445881521099734106334) (lf 1130507971886301232) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805780631) (lf 9371954879332323426328) (lf 8191291207615796346916) (lf 10805780631)) (node (lf 1144019871287656606) (lf 1008908577555300404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17114587343) (lf 1103463281693196296) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 6124985639985762959368) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558448218178) (lf 7527136373262611120182) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 109412288176133265261412394) (lf 1103475377126588436) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342687) (lf 936849886690279432) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 1106020) (lf 7305703368091958116372) (lf 13221568645)) (node (lf 909355) (lf 123151745187880) (lf 909355) (lf 909355)) (node (lf 184723389907016) (lf 981890278997311552) (lf 184723389907016) (lf 184723389907016)) (node (lf 17114800375) (lf 891802894427799588) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 774702701744554008) (lf 7231871362397781671968) (lf 1812111379)) (node (lf 34638576050203) (lf 1035922479140732972) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239449) (lf 9150593983432754987092) (lf 15101239449) (lf 15101239449)) (node (lf 3195139) (lf 138001998348358) (lf 3195139) (lf 3195139))) (node (node (lf 155037179535378) (lf 15033172008) (lf 7305766428382346068006) (lf 155037179535378)) (node (lf 106115557171377) (lf 109957874253876) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 1130500272620437512) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 7453160220494521352200) (lf 3440955) (lf 3440955))) (node (node (lf 11074289796) (lf 112163608428616) (lf 11074289796) (lf 11074289796)) (node (lf 14027399367) (lf 918834386655871030) (lf 14027399367) (lf 14027399367)) (node (lf 7449960551) (lf 1103473178237517846) (lf 7449960551) (lf 7449960551)) (node (lf 3441003) (lf 8781650052977196253192) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188989885655097348) (lf 100064886702132) (lf 6272586621870053474326) (lf 1188989885655097348)) (node (lf 1466419) (lf 1116994970222805032) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 954873078876897352) (lf 15101206673) (lf 15101206673)) (node (lf 17249018041) (lf 1103486373450989606) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182836929063844724740) (lf 6863008534118911098904) (lf 999900283084193824) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 9150503889449974857772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 9371954915616207143002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 1130525565012131902) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 11543593004) (lf 891813893100847152) (lf 14966579355)) (node (lf 13624713411) (lf 1035944469373550644) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 1103463281961631756) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260743) (lf 7674566185375712411656) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 139651667968076) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 1035927976699265078) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941681) (lf 1130491477735243802) (lf 1941681) (lf 1941681)) (node (lf 3539321) (lf 6051207673089068548108) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 918817895927611416) (lf 7305658327697637818380) (lf 1204357)) (node (lf 59926403915789) (lf 868452) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 954865382295502906) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1130500274231050272) (lf 2056437) (lf 2056437))) (node (node (lf 112711552835717) (lf 1117004867103031372) (lf 7305703369191469744150) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 116554944118824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 9150539935839179931724) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007229) (lf 1130512369530224682) (lf 2007229) (lf 2007229))) (node (node (lf 6715326495144419672198) (lf 7822338305145354944536) (lf 7674638258362913259556) (lf 6715326495144419672198)) (node (lf 106115691405471) (lf 1116987273641803820) (lf 106115691405471) (lf 106115691405471)) (node (lf 192420978090074) (lf 136347495776356) (lf 192420978090074) (lf 192420978090074)) (node (lf 3277083) (lf 1103512764549021776) (lf 3277083) (lf 3277083))) (node (node (lf 8265006124671624741008) (lf 116560447045686) (lf 7674737351848366751806) (lf 8265006124671624741008)) (node (lf 117111747289283) (lf 1117019159478976564) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892553) (lf 1103503963892465676) (lf 1892553) (lf 1892553)) (node (lf 3490133) (lf 828755799051681800) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 12483387450) (lf 6272586620770541846548) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1008900880973791272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 9372062984415078187066) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 1130494776941264932) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 102264782405656) (lf 828753601236353050) (lf 10805715085)) (node (lf 106115288719513) (lf 139646433263656) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568218308758) (lf 9371981929517390020684) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9408965512754617893054) (lf 1130512369932877872) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805780629) (lf 1035911484293300248) (lf 828759099599880230) (lf 10805780629)) (node (lf 175926223028272) (lf 1144016568389681204) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051105) (lf 1103466580228128776) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375413) (lf 7305577260705321746440) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 136351925076026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 864791190724673590) (lf 15503843527) (lf 15503843527)) (node (lf 7315742821) (lf 1103486372243030036) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 7305766411889671651336) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 1138794) (lf 882806691967041556) (lf 11074183301)) (node (lf 11142328850567661961254) (lf 136347495333928) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14027448525) (lf 9150593972437638709312) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 1103496268921569316) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 954846689523728408) (lf 828755800662294560) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 7527091331768779194412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950537) (lf 1117009263874310228) (lf 16711950537) (lf 16711950537)) (node (lf 3260675) (lf 134705074077790) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 17046683688) (lf 8781532975879558823974) (lf 120409073868947)) (node (lf 7121298999747529801888) (lf 1144024264971190324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181475939) (lf 1130507969201946632) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 5903651732698609958920) (lf 3408193) (lf 3408193))) (node (node (lf 2751782947) (lf 13422592072) (lf 2751782947) (lf 2751782947)) (node (lf 13490512009) (lf 954863183272247350) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 1130500273559961622) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 6051198665889813790732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379382255801213173892) (lf 123154362794036) (lf 7305631311597431685142) (lf 7379382255801213173892)) (node (lf 3959873587) (lf 1116998268757737512) (lf 3959873587) (lf 3959873587)) (node (lf 12470404363979179180050) (lf 981894677043822664) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1007723) (lf 1130512369261789222) (lf 1007723) (lf 1007723))) (node (node (lf 116558434312338) (lf 819738702179123224) (lf 8781532972581023940640) (lf 116558434312338)) (node (lf 12953559227) (lf 954857686116761644) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 1144034160576069722) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1103496271069052996) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104918) (lf 12482723892) (lf 7305793455477668479024) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 1008926169741606964) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 1130488178260787212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 828752500516749320) (lf 3162443) (lf 3162443))) (node (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1116992771199942710) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712305) (lf 1130500273828397082) (lf 1712305) (lf 1712305)) (node (lf 3391869) (lf 8781325796003048243212) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 83571944226840) (lf 7305703363693911605260) (lf 1204359)) (node (lf 103915728511147) (lf 136354877866086) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 8486484160886587736122) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 138001058627616) (lf 2056439) (lf 2056439))) (node (node (lf 918828891648401546) (lf 1117009264881107028) (lf 891813891356016662) (lf 918828891648401546)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 981896876067078220) (lf 14295802005) (lf 14295802005)) (node (lf 69826438225983) (lf 1103496269324222506) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 909828290805055524) (lf 18143619768329)) (node (lf 140200686117023) (lf 918834384642424884) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 1144050653250650218) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 5534653800828964536328) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 12214681654) (lf 2885984291) (lf 2885984291)) (node (lf 954875284611965122) (lf 7379535399074901999670) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61030211084363) (lf 1103464382010146836) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440987) (lf 828759097586614280) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 13422911560) (lf 6494001592850987663380) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1116987273641295912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 1130500274499485732) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 116558433779736) (lf 6125057710773940551712) (lf 11879456905)) (node (lf 105565532897432) (lf 819749693805723692) (lf 105565532897432) (lf 105565532897432)) (node (lf 1745049) (lf 8265123246295321624660) (lf 1745049) (lf 1745049)) (node (lf 17249067201) (lf 1130517867491098672) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349897) (lf 426024) (lf 7674638259462424887334) (lf 101715631349897)) (node (lf 106115691421881) (lf 981890277923356724) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348640) (lf 1103472077786349576) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506485) (lf 5903633718300100444168) (lf 3506485) (lf 3506485))) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 8043681236124437119030) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1103496267847827476) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 7453367386077380771848) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 17046790270) (lf 1071957876316946452) (lf 1122439)) (node (lf 4362477609) (lf 100062269456424) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 1116998268758032448) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 1103512761596231716) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 774702705502683160) (lf 828759099197227040) (lf 12013723795)) (node (lf 105016045559963) (lf 837764095402262572) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 9371981933915436531796) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 1103489673596534846) (lf 3514795) (lf 3514795))) (node (node (lf 981886983751221386) (lf 105564659515436) (lf 7453277332776530870314) (lf 981886983751221386)) (node (lf 9445602264933327044768) (lf 112156897542196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1130512367248523272) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 8781343808202534502408) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192706764834) (lf 139651399532616) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1646789) (lf 8265123229802647207990) (lf 1646789) (lf 1646789)) (node (lf 1958125) (lf 1103489670912180246) (lf 1958125) (lf 1958125)) (node (lf 3424627) (lf 828743704692031500) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 954863185621057590) (lf 6493992586751244533782) (lf 1155211)) (node (lf 12550824099) (lf 109957874253864) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1035937872303915080) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 1130517866820010022) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 837753100688637976) (lf 7231871364596804927524) (lf 1237015)) (node (lf 1564735) (lf 981879283478380588) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 1117012562409242714) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227925) (lf 1103512763743715396) (lf 3227925) (lf 3227925))) (node (node (lf 158336117121048) (lf 14227767348) (lf 936853188446388286) (lf 158336117121048)) (node (lf 8338874188302428700867) (lf 1117012562409111604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 1103473177566429196) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 7674584199774221926408) (lf 3457357) (lf 3457357))) (node (node (lf 7181131819) (lf 123159932829786) (lf 7181131819) (lf 7181131819)) (node (lf 981897982156300426) (lf 8043645209526441345082) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007735) (lf 1103490770692259866) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 828750301761896460) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 1143997877296545816) (lf 936849886958714892) (lf 1335435)) (node (lf 103915460059277) (lf 139654620758136) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1008908578226700346) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 1130512368859136032) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 123154362826848) (lf 7231979443291280621590) (lf 1695889)) (node (lf 105015642742935) (lf 1117012562409111592) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 1008918473831350348) (lf 1728663) (lf 1728663)) (node (lf 14093884496544365527102) (lf 1130534359763107882) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520954929301) (lf 9150566928849641881624) (lf 7305793448880598712356) (lf 88520954929301)) (node (lf 140200551833759) (lf 100062672109620) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 138000521404464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 7231754255613330292744) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 8264979114614571089974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076801067) (lf 1130491477332590612) (lf 61030076801067) (lf 61030076801067)) (node (lf 3162463) (lf 7674638242969750470664) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 7674593213570546450452) (lf 4630814725)) (node (lf 516145) (lf 105557411659816) (lf 516145) (lf 516145)) (node (lf 16040845519) (lf 8486457142587358347328) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1103486373316771876) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 126454038577176) (lf 7674584212968361459744) (lf 14027202705)) (node (lf 1116998273120780440) (lf 954857684640104492) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040009) (lf 9371927890719907987540) (lf 2040009) (lf 2040009)) (node (lf 2105537) (lf 134702926594110) (lf 2105537) (lf 2105537))) (node (node (lf 6789122479188201341064) (lf 13422362664) (lf 909828290939273254) (lf 6789122479188201341064)) (node (lf 106115691389089) (lf 1116998268757737524) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 1130494775062216712) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 6493929528659879837704) (lf 3424567) (lf 3424567))) (node (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477224663142137864) (lf 9150485880549023481910) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1941677) (lf 1103469879702585366) (lf 1941677) (lf 1941677)) (node (lf 3408231) (lf 7453376393276635529224) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 9328951336) (lf 7674737328758622568468) (lf 1122313)) (node (lf 12953460909) (lf 918836583665713192) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 1144019866924957760) (lf 14027432081) (lf 14027432081)) (node (lf 206716307161204) (lf 1103478676869480486) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 83569595023384) (lf 882806692772347936) (lf 1220629)) (node (lf 105015911276699) (lf 864785693569187884) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1008926170010091610) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 1130514569895690302) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 119858310889516) (lf 7453367404769078444074) (lf 12819112095)) (node (lf 5033730115) (lf 1144026463994478644) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 1130517864806744072) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342661) (lf 828750301493461000) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981061849222) (lf 13691027532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 9371927874227233570870) (lf 14027399305) (lf 14027399305)) (node (lf 1958065) (lf 1130517865746268182) (lf 1958065) (lf 1958065)) (node (lf 3424633) (lf 7453151215494289850380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1155085) (lf 1008908580441292858) (lf 828753600967917590) (lf 1155085)) (node (lf 1387172460461703188) (lf 1144024264971190312) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 1117002666804592712) (lf 14698569923) (lf 14698569923)) (node (lf 1711434936395595868) (lf 1130534359494672422) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 152835740336151) (lf 8265006119719660945432) (lf 828755800930730020) (lf 152835740336151)) (node (lf 4362592311) (lf 1008900881242652716) (lf 4362592311) (lf 4362592311)) (node (lf 6241869909) (lf 1117015860944076896) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1130517868967493702) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454623) (lf 15435874356) (lf 936856486981271620) (lf 123708011454623)) (node (lf 55530236715075) (lf 123152416636980) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781959) (lf 1130500272888872972) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 7010510420318724866056) (lf 3244369) (lf 3244369))) (node (node (lf 837764100167843978) (lf 136354072559706) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 8265042167208377647162) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 1130534358689366042) (lf 1007715) (lf 1007715)) (node (lf 3408255) (lf 6493992581253686394892) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p39983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x366a912c6830d024892963c0ad00d947b602291eca58b015c05c83e100e94b0e33b8e9523d63a3a960c02d01054afe0f181e71a754af619f80b5030d4aee33c867502d20a5419452b98e2e4ade3ec86e0a553079c95452b584821b22957c0c301964aba90dc27d24360b32959c7fd0e854ac61b3842aa55f49cc6f552ad81520ca2955c63304fa48ac32f52a9805e0192398c73104f94a9e33c86750c46185c0af927705520ca2952ce730ad63bea375c7eb0dd546be305867f235e1f4a36dc6db0d394a8e31686db24594a862b0926d8c1649b43d9528b80ee4a2a94fc96512fe06f45065265885a499294ec7d90ec9499603b867724c94a6e1b183aaa5333acc8f58eae82b301e40ac524b8d9209049255297848e1b2294ac065000203ea8e1c04523854a0692f8df0a4971b2492592811d454a4603e842d01554a06943926900b619e433b867505260ca40ed80a1015205b40b28027033a0fec1208def1afe38dc7418eb91d66137c104895ea497016c925819d25024a42949c7d90df94a4636482411d454a3e1238e86a51b01dc92d52758fd21be2925d24b00ee3654364824724e94a2e0208090a5030a4c0ed527580b6076c1498e86a4971a1434180771b2a08c4008924b013a0242387c7cf0e1d492e342868300ee365411886790cea0ca414980911dab1a1434086790cea0274057924a9b2b19e494046c98d0a1a0c33c92750d9201dc6ca8dbb1daa08c4940c1a504013b566dd8ed524d719e433a833d05260c8a6ddce7f0d9249d49408ebd0432090c74f4d958d9249d410e82251d3e08ec75e46c58d8a1be407e470b80ae01b2364c6c9014249aa364d275250e49f471586850d06365474f8237251649ac052816d02d205947898de51bfe1b240888117022636ea364c0cb0cea090c73f81db050a03ec37c86fb0d8a1b24389870b02ee051c0a2850d03ee2872935d275250e19e433a926a9b7736ec6b2804f23dd49ae9358324a51749d46ca8e9f0d0a1a0c11b819d048639fa944c7eb0e1536566ca9275250e080c33c86770cea08541008e590046009c01b92731bfe020437486c50e124a2419280a902da05a41fd8f131bca3c2c06584df028d4a2693a926b250f1a143418679046a4a1611c928380f6067c1005281847a39fa93fc7e90ec149f60af86790cea0d0c1925275a4ea3b5293dc71302ed4966311861700b2016c1549258a4eb19e433a92751d7a0cf41929279813a099293bc6790cea057c19f8324a4eb49a411d8e9e8d9b1b3437e80fca4e7059491d527180960242937c6f90fd21b7237ac7eb0de949b63fe87d2a4d70cf476a52698cf2499e03d81fca4cb105c1fb51cf80fa473a931d1eb095d4986020806c8f8b1ffc0e5c7f10f89056633c867702b1070e0e180110395497e33c867724bb01e40aa415981aa056292dc0490121496633c8675014a0ca292bc6790cea495604e8328a4a7016c0ce81daa4a3015c039524f892e03c2926c05b033a0772925c3590649492631d869b248f469432e5245808e0f52921c64124831a6c36dc7fb0db61fb63f6867ea47f02d4036523d8882108291dc6790cee48e603c8158a34f18ec8d3523781520c923a0c6b30b9a1aa236cc6d90e8148d616687430db61f6c32f521ba4361d0a919c1a7035218aa918c48d0f1e198436bc6d70fc948be31e865ca45b18ec90e5211a4221d0a915c7dd24531fc439846d58fbe1b543a8832ea44f09441975225888217ca911c1a300511d3636d874ca443190c34e521f82e60cc239dc7fd0e754876336869ca4371ff439751d184fe1cce33f91d10e6548662de8692a42f09a40e9828c8faf1f5c305521588be17ca3c5c7e10f15484e33a86470d511c1636b87048f0f1e1c3c9c7fd0f2548463fe87daa41f02ec132520d8daa1cfc147520b8cf20b9c174827703f54826900862aa40f1f84399520584c602aa901c5d70d25480601180250ab147fe0d681faa3fb14d48fdc7df0fc21eaa8fcc64306020a328fbc1a1033e479a8fad1e723e701ec0cf81faa3e30c4417351ef80ae02dc03651ed80ae0f8c03951bb86da46ea8f5c07d086a0db41fd51e981d6008c0e342eb8cf20bc417551e78cf20baa8f2c6750d6e478e1798692a3c3027c0548188a3bf1d9c8eec7cf0dfd476e02e843523b30ec42ba857f0c55475e05180a700514756317856723a719fc3db91d18fc21fca0d1c1a1034618aa8e7c43707f54736334813b09a9472e21f80aaa39302d40ae81250311471e05a8057026e01b28e2c0b500ae04e41ec806e8f3f04bc26a41918fd21e7a0c5c191013a062a8e1c05707c201c28e0c057016e01c28dfc05707b601c28dec7610fd21dea8ddc07d086a0fca2a3c5470d2546e66ad84df1ac146d603e836723690f06217805d07820d941d843d580ae02e41ea8070a36f015c05c83d500dd46d620a842d07e5465e33f832f0fde1fc43a746d38fe61b5439987ef0da61f748cb51b38a0219c41f385b109c646c633f8793235f1ff43f651ad8ce216c41f385a6a35718b432f856123531f743dac7f10f69139631086130b821a4a231c4fd09c9114622884630155469e32f869b234b1f6c8d1c7fd0ff5468606d81528cc718b4331519f8c5a467631f8660a33711d423b8028a33318b48cbc6610bfa09f28cac67304de0be4165519383a607aa32ec62d0cb9) (ReplayFast.packedGroup 6 0x1e433b930d261f030c0ab530d8e860a1468d52e38cee247433a89331c36389c28686971246467471552cba4be047a91fc7ff1b3f1fc43a24d1b82ea03ec471d2930e2d1a7608c8dc08beb047c4a58d1b2632240c2fa832f03d24b2c47145f58cf223dc33a89330cd61d3c3a887550fe21f843ab87450fbe201c16685f50bfa1a7498786611261346e0ac8ba30232045c9798d98974705646e0811506134bcc6cf411f8e86252c3428681023e37bc5d18d1b1bce0c2469881e71be237ac14982971be60d546de811726310c265d1811f0612366c340868300ae010c03680b925c617ca68dcba30612366c68d8d3100ae010c91f4d1b92961d0c08f8def1be24c3411f8df297470c246cd81351be1047e1848d9b023e015c02180b7026601b208fcd3117464c245d183091a361d0c31186170cea19e408f8dbd054e0abc158834b1bce045c49988f71262238c135827f262f1ce43ab87e726054c56027819d04be070208fcba30612366c08f80cd12964c746f581e5262d2e8e3a19315263604445d1931d0c46185c30782a4a63b1d0c14b8df097474c5498d81111be636f45d181171bce02ec98e8186a6431e0c3a586f0a63b02846ca82451bd94c5698e8743050a19d433c927d1bce0c9498a81691b7a045c033931f8dba1fa437c80fea63b0c246cd894b0cea19e4031931b064a05b46fe8df1026a4c3c160531b8612366c3a186230c2e37cc98c813502460a9a98cc6750cf224a298bcde9009e03aa98ac02d006235bc6f49305816208941324309861237c409d9304a61b0a4c93e930ca60b4c546f8874306120abc33586750cf226044e08a1d135a09ac17e9304a62b379c3a183091be20abc4a5866b0cf226044e089ad065a486c6f981e3052637aa938c077016208949385311a6161d42965c66b0cea19e449988f712060bf490d4929926623dc17e890286130c246f8860f8cd20b02184c743129637c41848d3100ae24a4471860f1bd24c4405b92caa623015c3428681262124a64a589290c1e37a4989c1bb141d4c466f781e31bd60a4c1aa80b525970f8c03a460f861234c46f880df2596183a494c3091a6237c4335867911ee24a46f4921b05ee183a494c94b037624a2307c6850d02183c8e391ef06a90c263a18df10562346c4a586750cf24c4449988f711c624c418487f10fba4c0a184c26b0cd61d1418482cca623045408c8dbd1bce0a5c1a5930d9bd6079c6f7460f81be183c310805309324bfe4c092819182038c4f8465f8cbe495e33f87dd0fe21fba91ac7d10e4523be2c084ae8e87265c3a188ef060e19d450e5231801e055a08fc6850d02048408f8352a33b1a1434083550bc61522690c62d08da13fc91846d78dae1e3a5edd1fb0a6d1d0e3a188ef8cf226b243dc6750cf20cf419147438e8619d433c919d246a348497c8bb1067e379c92b867717b619d45f8887b0cf24aec1948dbd02da37f42868be1097a12e4477807525fd34863a18df102ca4a023a1cec1246a2c7c69092350cea2fc4335826b059a1d0c3fe87db260619a45f753038c76197a3cac7f10f2948d691a826f129619ac98693030c660b343a187490ffa1d5c397880704fa06ec687866b244219dc675850d097633f2981d235261a2e44335931124424c0c3ff53118cee2dd428684bb16fd4c36321866b0c5a197c3ee93038fe21d14975523584de19ac33a93031a2e18b431f9234a597366c19f8de7022604646de8d31008a4b2a981c6750cf219a476092f91be146764a5866b0cea19e419583231a424c3413782cd0e861d243fe87570e5e1f6c4039311233a4c4c9818b9304fa06ec68853038cd609bc16687470fc21cfc3a187fd0e5e34844a5930323f2078c0e9827d0b1a2e32989c66b0cea345c91086751a2e19dc67b850d097a3412988c6790cea0cac19182b71d814c3e33b86751266247428684bb12454c3633a867906560c8c4a58d210cd62c7c13582cd0e861ff4397827d03762fa2985c7e10fbd4c1e6f981591ba91e263f8878895bf18cc135827e95b319d433c8ad916220bf456f4ba39bd637cc31186170cf236f41568289260e2e8a984c33d1be14c1e33a930705f20c1c62f53078cea2fc417e8bb0a60b1d341665303a5d61d36197874d0e854c0622d85f2a5ff045c69852fd84d609f297dc0790cf207f297cc16506511b4e369867ea5ef056c92f52f58a9a46aa0acc16302b14bce03c92f18cee19e497652ef80f219dc33c802f1b624bb60678156a5d709bc18382cca5d302bc94647fb8ffa1fec91652e78c5a09ac91a4df99bda16846fc51b9a37234c26d2cda524d208ec74352e5886602aa970c23b25b708f472e4da5847a4ad495d92db24ee369497082931b9238249718d3f022e22a2971c04300e54b8611e92b524d219d433c8329015217542be823b1cb9369695d92770c2e19d433c86211b4a016c149832903c205b496ac587095d36966e48e0925aa369296fc0ad25154b760679272a5b74ad417b92d90b864b6a92dc09d0142496a969c6750cf24b4a90dc63324354b6e335867512a225ac4b48633234d4b6633a8679056a0acc191407380ae19d40368073013e4b5e2c785d4a5ab044c45452d386520abc19252d18baa4b3e2bd84aea59b01640b48295021d4af609b92bca597015c094829524ae01b290dc26b24354b2607d80cb018a)) (q (ReplayFast.packedGroup 6 0x185c31092ce8007045c00185f50e2e1f6437086fd1a3607440324d1b822e000407e45f59a36000c0b6811702f6366c37c87e90dba0744032802b005a00cc11e8eb90a6202740508d7f1d5617d475b4d9b822e38cc34086790cea000c14283230d0a05c468d835902ae37b46f480fd018603146cd804f1c8304d40754e339a36045c0ab83050dba1fa437c8ded047a37ba6f6c0cb01f9346e0018285022e055c43d8df10196346c71e8db18e3a0c1268dcd1d04863a1a001c157047a2b646f78df1067a000a182c1e5006201920ebc155022e055c0eb8d1b060a37ca68dc24903ae055c0aa81171bd60c160658d1a83af075c1828e688f4b02a433a858d0ba90c160ab8deb022e0c1434ec0cb0611075e14480f70d39055607b86750cf20cac0aa82850646075c144869d8d3a1e9401680311b06390493888ef847a4c8a3d2c1571be6032c08b871f80ce1c7636286dc8d3b05c407b815702de0ecc38e8ee30d3a3b641db86e48e3b0ee4372c4a11db91a760ab8df30196045c054809d01fa1be43f486e90e2605dc296846907fa10749608d828beb107404941d7865619e433a8155050a0c8c73482f90602075a184c1450d9a1c320ebc6750cf226c20aac32b022e055c04e80031bd61cc437c87e90dd21b740aa8e2f006201940f48e6104ca4bb410180811af1055604e80a102aa0194015802d1af249c40488e61043a4b820aac32b013a095c730927104ca35e4101802d0101000e0ab80a9014219dc3418309047a000c6f7815503ae37a468e85ef0bbe37fc9948df883af045c0ab80a90cea07940ca86e504961e946ff871f03ad000e11e8309022e1cc437c87e90dba000c6bf8db1005a07940324003822e1cc437f87cf0e3a1be43f486dd015219d4121869d00ca092c00180310bea075e0eb87018ad2175234ec1e50496177c2face9f1a3a3962184c11706121cc437c86ff0fd21f3c36e871d0bea079c0f28db125ee4c141218e328beb045c054867500ca08f4121824b000600c471b81d725ee15a42ea8e9e8613055c11e82431bde4bdc6f64157814219dc33c87010bea49cc0b3816502b2055c74492730152185c33a8621049a467474f4157a63e056c0ac81570d3a045c184415791de4c7c0b280a9014a028433b867902ae008c01280c307f603ec37f87cf0ece091412381dd1dbe3ba42b4858725363b7299bc24504763a9a99ac2451d354cce2c385d491df1c0405086770cf223bc2fad3330bea3972999c70102ca4cc61228e68a65f093474f48ef850a059c0ac80a50c2e188447781e0a65714c4225531f82b21c046e492731b9a05040aa80a9014219dc33c92ef1bca16846ed83fb004a055a977c0a9252b19d45efc57d0ba91c060b2815925e22f7c38081e703ca36c61218e3697bf4cac380c24917bd1b96372870125292f7e6d8816502b64bbc70d8117263e01925cec6770cea19e45ef82fd17394cb608b80fea6570794124932a9c0b383468e8e04a6570594993ce411a3a090c7444db1a64e07446d8532987ee4ac41fd532782ca0564978c2491ba936c60ad816505124bbc70d811700ca1b743f486f91b6117d62fa82009b6305940ad8e1b022e4bc46d89325818a03f2978c0a125e14c8e75382891b9d4c7633a867925f14c6e06582c7051205143989319a5261c3271bc6791c6e4a0c741530f852a21ea68ec19f1a391d763ec875ca61b067c11a53078bbe3982981c0cd25991da63a58768a5db4bdc72e824725d94bde03b8679043207f2976c5df1cfd4b7602592d5843a067c0e052c98cee19e496480fb00f24c3a939c07b1b2948c698883349b3302c41324d1d8cf201ec10a81fe8d3b045434e4ba3a57205d256cc0cb0fbf045c68d47458102019c3a1d2b70dd91cc606580fa8e4719d433c866182ca0c922fac02302ad055608f815524621d0c93981c6860718b49814155823e4bdc1818d1d023e05640aa87df00f21d0c4a5805f0d0a188c30b86830bea1d145d1863b1b320ab40e68d950462094433082c58e461f8a0aac7df0606047c3a1894b00be4bb496a92dd0bea2e8c1578d9925f638cc68e86791c822b640aa8e3704b24c0c5fd8b3d0fba0b143f8873082ab01e433b867904ca02740aa52ed823e1d0c91881c124e7056431186170046067493982aca597096419a523180f219dc33c92308fbf1f7c08f4303823e0c0c3efd2f725950c0e96a862d129607a408f874300be19e498187df0fc21d4496e85f506062e8c1578b2b167a4b8e17e832ea5bb4bdc08f52d5823e4bdc3a2474d8d0a1a0c33c8201046d1d1608f874300be17d43a28ba305662e423a2d2cb0e8617d408f805f17460acc157894b0cd619e462e8c2b05fa1d32181c94b03d21d0c2fa811f00be2e8c1578633259619e498187450fbe09ac3f08bfb0ea20c0a3a2c94b0c661d0c08f805f0bea2e8c96593030fbe1f843a887dd0fe21d140f482af25aa0c0e181832ea5ab19ac33c8bfb05a2091416647238fa21c8c0f552cb8cd6252c3a1811f00be17d45d186750cf230b41578c5f17260bec3a6c26b24360b340f4874c9b3305949694ba382b2188c30b813f25ba0a9a2fac11f02b201e433b86790bea2e8c08c811725da36628ced2d50ba917d608f92cb02ce05942fa832b02b219dc33a8933123a4b8c98693071bc2143434b8923233a3792986c679023e) (q (ReplayFast.packedGroup 6 0x19e43108d911b8a49cc7448dd586520a7c2574dc5802a36446e080030cea19e40ab824104960c94730833d1cc937063648ee89b2300546f480151a370bdc0ab4bff805a02123efc4df002a3c2c43f807b0fbd21fe1238e948fbf365437fc24b1ce50056001867710fe005403e91eb08720fdc1fd8f0107fa0d6c1b38ef5076e1bfc786807d087219dc3ef46ff8cea17542b48447237a300a00ac5dd10fe3c345ff80151d3619d42ea856910fe3c240018679048a3b9c19486ff1a360d8c6014d1b8af63c02601c3b9074d005643f80150cf201ec6ca82011cf6067c6e08e5497ff21fc78480a317fe3b9c6018e9b0cf2000c33a832510fe08ec75c8c4b867a3b4237fc2850ece1f3c37f823b04863ae473d927d053e389c68d8dda980719e46ca82011cf6067c72a81e51b212ffe43f80a31cfe4cd243fc5dd1896005400186770cea1a043418dc51baa175443f807d23d60fdc1fd80270036004c1b380ab085602bc04680b10a92163c0e28df917fe0ee41db8ef097ff19d433c8c030a1a2ffa43fc6751baa00546258dc509be000c34086791dbe3c1c1928e1b24fa37842a48e210a6221fa70dc23b1d653786902833d24b1375662584df0c2e188421e84391c4a12ba6e2c4df000619dc33a86791b8a17546ea807d1c1e0fec744801b064a4814741857d25c1375600186750cf23b7c74a832500f636540fe8e7304be08f47594dc58cf2028c21c8e951b2a0804739819f1c9a37060f2893a8fbf0fec00d87de828719e403d82010032050a625c24509be19dc6258dc500fa10e400d83fa8fbf19dc03e8e3307ed050e34286830cf201ec0fe82010156067c70d4015828638ac00a8de1000619d433c8eab1dce0ca4192828506561f7c71392771da1360e00d80aa802b17743418dc100fa19dc21c83f707f60d9c21580130036009c70791eb002a137c7158143000619d42ea80ab0ad202bc04680b10b1e07146c18df91cb2394c7718dd51d6d37e66fc8e491d5e37561028da49b0738349618e991b9a0ee46c14dc1802a137c7158143000619d433c8ddb1dbe0ca4192828506561f7c71092771d91005626f86770cf20b1c6ea8019002a006c05382011b8138ae7158eab1dce4aec7684d919b223b561218e9a9b233c341f28683047a3ae497b8d91084e10044a04eab858e3a6c03d8e7f9b2a092473d4e2b8bba19e402c8dd51c5637e40018675064a4aec26f86770d06389403e843907ee0fec055836704c63b542154e2b8bba137c02c8dd51c561a0c26f8e2500fa19dc21c83f707f60d9c2158059000619d405585d50162163c72c8ee325763b5272cc3b903ee274a715c5dd1c5538ce22f80aa9c57016400186770d06389403e843907ee383c1fd8e8906ce4aec21580ab01623b52712cedf25763b2270dc0b30471383e33c807b0402009c33b843907f537561638dc58bba137c00186770d06312c03e843907ee0fec0138367085619e411f80ab040202c47414c4b9d2a01ec6ca82491ce52fde6bf8eaf0bc63bfa001c00324e62fdc0548dc51baa1b241238c4b1c1349ac7434e05a4e63a1a6edcde109be376a6eacdd5048a091c76e8d7f1dd137569398e891d1e35fc6ea4dff9baa37fa6fcc6771dba3b9c8f584df1dbd37167028df917ee000c9398dc502da37fa702cdf917ee000c93981691bff3ba41238e889bf3000c5fb8de9a4e637526f2c11701f9362e054809d014219dc1fb80931b16137c6c84ddf9bf237fa6eac245265d373e2858dc58746185c31084ae9b830fec74a4d9ba56e1dfa6c1c1171b35312e0018c4b1b063a9c977924a9b3703f48ef83a89b07000c9398c4b048a3a0a6bfc6752665346e08b87309897000c9398bf724962e725fbd2ef00052e7699b8a55847e3a22477c57b1d5d000e477800302d22954124823d0bbe3a9a52ac8ef000605a4734823f260d23be001816902af055c125824d1cd1055e73f82491dd105562d08c188007000c6e48155049637920aac00302ae36f40aa8de1014202a433b867911de3734100802707f6376c26f8dc9033e37140f28681049208f46ea8dcf254e178c6e08ddf0a9214c454b48ef8006090c6e44155800605ac6e4816d25e1000e0aa824902aa000c47781e703ca2fda477c00302aa03dc3118617055a29541258ee90bbe23ba2fac5a11d11000e07b80031a3617d40aa8157254e379c6258b9c9ae7097c9344c4b83ce07946254d1b82c205b470d4c4b9c1e090c7024bf7a64e3a9a5d5c66905751f563f887d50c15295605480a10cee1a0c33c823d0486092c7538e891dd2080497b80271b06178c1fd8ee3084e3b7c2008a54973b055400180f70cee1a0c9538b9d1c42137c11e82430496383c7068e2b25ee35cc2f18e25084e10045414b9d8152028433b867907f6009c10082431c1917d677392a71c4d075e17e899a82ab000c07b81570cee188c30b86211bd638249538161055a39a473d81d702aa19dc33a8679173a0be41808c1a83af000c70481611cf603dc9538e690c46185c15681571bd602a405086770cf2075c72e820103fa009c1fd8e7309be17d412f823f1cc117d633b86750cf22eac625830717ed075e07b80031c124a9c998415589be498c739400382aa075c00185f51a360a1443d8e649a3705540eb8003255e1f7a2fac1d702da055400180a90cea398495a85d501ee) (ReplayFast.packedGroup 6 0xb240f28ea3079231bc031891d25b22dd467b931704f9226e9258e611d7a1a1433b861f0c2e1a0c33c83a30ad6162c6788c171536079471b81ef0b4207cc7598af924ca08d23b2c1551d4e1cb41268ebc8e5b05540fe85dd1d6d1b86028924e84b719dc94c41fd8882055434086830be607f400186750cf2096c19486e1252a0a4c76046e182aa1b84396823d1b2239ba396c43d1a351b86757843d1b21096e0fe81550dc2096c37fd2731739096e0fe86e104b607f411f86e182aa3a9c757843d1afe37e20fec44102aa1a0434185f303fa0ee400a86770cd619d42e186e105ee17542c7858d18e631b4638862f234d1b860fe92950fbd096e11e8e6883fb11040aa86810d0617cc21f81fd0746000c30b86750cf218846ea8155266e07f493986fe83fb11040aa86810d0607f42f9415782ae1d946dd41fd82aa07f40f792e1048639820fec679000619d43ef8325065610e405183b902aa226c10081fd033e080c44e823d1c5e00c40f480690dc21f64396825a913b05547308eb31c6e0d8c01881e500d21d8636e87e90ec20e9244dd2db1d051f7e0aa87df10fb39a411e8ea68fbf05546fc46ff82aa17d652a8e8282ab1bfc44d927304a2000c33a86790fbe055493e832506520cac142829f0bea2fdc36482471c1a2b646e645f59b9e091c6f041558fbe1bfc44d927300b6094400a800302aa2fdc2fa8e1b10fa22722facee31b8202fc6c185f5015521f633b8679058e381443e88ee913b19dc33a8e9f1d123a6434b80bf1139055672a8c4b1b9e378470f8e0502a9387e771842f1db9381633b86750cf20b1c34b8c1a9bc3312c788842f1e09373e74c842f1d1d312e219843d1dfd1f7e37f889b24e6000c33a86791d720ca4935829f1bc239fc3648dcf18961f7a6f0ceb91136000c33a867906520a7c37f92731bc21b246e787df0862091c74c4de18746185c3108eaa91df02ac05f8f108dff3a5444d92731d721bfc6f092950d9223bc1238e9a9bc31bfc75c889b000619d433c832524d649f417b8e95088249cc00a86770d02142c94785491b8235fc6f08e1e8dff3ae444d8e951c0a389494b926b0dfe3b42712ceb90746226c00186750cf20ca414f86170c42142c25745f58bea3b7a70dd273002a000c33b867902aa38947248e1b058e30642d08e2682ab19dc33c8f011d363c4c8f582c702aa3c2237fc3b9000619dc33a852b0a5a1bfa75cc89b1bff49cc2ef8dfe9d2b226c9398e9524d63ae4760928f0d913b0621e8ec69d733a5475c86c9048e381644d926b1c091f7e3ef8e9a9d73188474a889b000619d433c8329053e185c1d18eab887e12ba74ac89b24e637fc74a8eab048a3b02755c89b24e63a1c74ac43d087e226c02d86170c42173c0f08297095d39fe2f18ecc9bc314c444c8de09137177c21d86c90cf2000c33a8325067a092c73245f58cee01ec2fa889a913b22740554e73817e37a272cc7630ee31fac3b84de980f602aa1fbc07d07ed1b9605d86e49af30984055487f81760622372c34b030d10ee2ef8156802b1b9443f8677002a19d4001843b0a5614ec2508efe97bf1be43f4927a8dcb2f7c21d801510fe1b9494a8dc124e623be25082471d1d1b96220801500061a0434188ef0dca17cc33a86230c2e19e41928329067a129415448ef90fe10ec33a85df0baa15ec4778d1b847a39ba372c87f002a2f7c372487f802a19dc33a8003087614ac5ef887f1a3637a494a924b1af137a643f8bdf1bd21d946e04de99a3621fc2ee8e77047a3ada6bcc53b1dc5346e43f8677002a19d4001843b0a5614b491283b90dfd21fe00a800308762f7c6bc887f1a363704625c2471895371614f8328989749cc33b8675189614aa68dc5e31b8921fe6bc80030cee005433a843b0a563924939852d17be0ee437f8dc11a3621fa37fc6750baa15a437f4d7988762f7c00185df1b8235e46f44e098cee0fee03e83fa9bd319d433c82470496055c1928e5d1cee0cf403d80bf24b202aa6bccbdf0876177c6e08d1b1bd2091c6bc4de98876005433b8675000614ac29683b90dfd35e61d186770cf24a942b5807d07f6397401382008dff1bfc1d44d1b877210ec33b80150cea000c295852d06c60e9437fc7610fd21dec225443b802a1a043418431087e17cc00186750cf22f7c00a843b1bd2005421f84310d021a0c2f980030cea19e45ef801508621bfc7718325067a3b3237fcbdf002a10fc6e08247002a10fc21886810d061bfc2f947658482092c73046ff97be1bfc9398e091d111bfe5ef80030cea19e437f87651a364bdc7448325067a3a1a68dcbdf002a10fc6e0824b1af11bfe5ef8015087e370421b86fe8ecb00b41b1840101061bb43ec87651a353956218843b1dfd394e02d80aa9c9b0eec2224e4980fa19dc1fd836700360fdc3418d83015638ae058842a97bf09145ef4e2789423bea712c4a11e093886296844897bf09345ef4e1b89423a3a68dc3b907492f7e00a8bdf1d3e01ec6ca8d1a97bf19d421f8bdf0bbe37e611f82491cc1364633a857b0ba9312e29d8e988fbf091c78940158fbe364477380150fbe3c4c62582411d71312e00186750cf2312c1924dc59dc649ac76647df8fbe00546e282471b8137a676e8325067a3b1a6c1c07d0cee360a6e2c2450fbd360e21680bf1b060fea3efc6770fbe47ac00186170cea)))) (q (q (ReplayFast.packedGroup 6 0x1236318848c84fb18cc13e46998cda1a62165c673059513a633884e888c719c423142d18ce60b42167c673059d0b3633982cc891718c4245469b8cda1a6a34fc66d0d3d159e31785668abf18bc2af45618c5e15823d7c7e10fad1cfe3f0873e8f0b1f843db47758fe21e123b7c7f10ee91c9e3f887268d971f6436546f78fb21bda361c7e90d851d5e3f4876e849f1d5c12747558eae1d523a4c7570e911ce63ab87388e531d5c39447258eae1c92383c7570e0d1eb63d787ac8f371ebc3cd478f8f5e1e3a3bcc7af0ef11db63d7876c8f871f443e447c18fa21f023bbc7d10eed1dae3e8876a8f731f443dc460b8ffa182a3a5c7fd0f8514263a585088f4f1d2c3d347838e961e0a3afc74b0ebd11be3e7846e8f471f3c3d147198f9e1c62363c7eb0d8d1d6e3f5875a8cff1fe433f479d8fee19fa3c2c7ef0cfd1cae3fa867e8da31fcc33f460b8fa6182a2ddc7cd0b7514263ce850888df1e14237424f8e56093a004c6d100111b3e36780088d971b2c00446c78d8e0022361c6c30011349605680410e15347e31992fc9a3b057c95e47418cea1d0268dc07b23fd0fce03e83f2812b01dc04a41db80b6076a1fac07d07e90fe603e83f883bf016c0ef41dd80b607720f0c05b03c1080603d820083f701ec0fd41ff80f607fa357c6750d5d1ab633a86ac8d5319d435442e78cf20b9a353c6750d4d1aae33a86aa89eb19dc27a44f78cee13da27cc67709f113ce33b84f2876301741d8410f80b2043a037c05700dd01d602b8074812701dc049409180ee024204bc077012d126631b849880e3015c03842ed8cf20bb2174c67905d10b9633c82e49a3301e48d0415380f2054a0a8c07902a113ee33b84fa802b0f9400a489b80f6226a636c1212605312e02291c097ef02e48e14ba3808e47125cec0031ac92be60018d6095b3000c6af4a9b8006356a52ac0031aad24760018d5291c7000c6a3487b8006350a425c0031a7d1dce0018d3a8df3000c69a46c9800634b226dc0031a5112b60018d248813000c69844078006353a1eac6b50d250eb65d1806486ef031c0a2435785e608c212dc25b11c605d21a7c5c10841096e144873082b31b743f486f91bc905563bd8448823f058429e8188820b14ac23c84f880db0d5c345834e802b055c3118617002a056412d401582ae19d433c806d064635cc082811f02ae01b443d867713fa055c33a8679065205b400a410582ae01b443d8df100da055c082887b0cea19e419186771d0e097c4d281f312bd04160ab86750cf20ca40b6887b002901b60ab86230c2e0f5492c82a9080e02dc082807b11360044084806c820b101c33c81570cea185c31183d5055205a4192925905ee1a0c082815506ee213c0fe84270a16047c05b86770cd619d44fe8a1d13c6136c12f89670b724a8c50d8593025601d21bbc11f0cee00544fe4105816e055c30b862305524964945815702d202dc03b80ab0082188c30f8621044a4b1c03881af020a00a404983ad071a0dda0aac1570c2e188c1ea82a902d2496433b861f0d06055425685df0b161b242d08e5d1d1e15ac42589fb03fa0f9c21389e082ab055c93e86810d0610246f38dfd02aa35bc2f184271bf61524298840113b91bfe3a58772881310241ea86770cf23a1c0fb89a48dfb01148f7440989be3b5473d440790fa0f56142815705ee19dc33586750cf20cf419280a1014a02740b684070dfa047c37f8d1d25ee49a444d82030022295403683d525b227f450e8a1b13c6137c26d8d8b08124a8a37fc67902ae19d419e8325013a0294050930f0c46187c34186210dfe24740209261260a01c409881af01ba00a4049838d08b2108248ec67902ae19d419e8325013a09943428683046e011409e91ee8dff0a1437e81570cf219d419e832502da000c8dc867713f91bf620381570cf219d419e832502da027405280a1123a347497b92691136080c0088a5507aa01b4088813125921be437e87e90fb21ba43868203153635bc37f80869537032c0a38d8b07ce021a52ac0031a6246e469d8d25019600dc04081470dd21c263f48708923b055c52a81571cba092c48e4a558b4224762ef8dba880f055c9878dc9123a000c0ab930f1a5a19e433a833d064a05b46de8ddb1a32028412882f70cee19ac97b889b1ada00441ea89b913b610242039196923b090c6e643d58d06109c1ea842891df031408980fa913b00941cf489b8cf2080243ec0031a951f7e0dd91aa8e9b0674396c05b0afa077221dc19d038d055e21d81571bfe10ea391c047236d10ee396843b10f904de05a805700f619e409b872300da0044020874d03fd1d9621885f28e5b10ec6fc4723808a471a37fc0031a6210142008df507aa37ea2fac01900220f3c03843c9817e10bc05541fd817e10c405541559bbe047a00ac4df1da1000e001925f02aa07f400186750cf20ca414980151be1096e391931d067a0aa20fec00324be19e40aa80030cea0c9400a8deb047a4c246f74155802a07f40aa8df283fb3ae40fe8157a4e6055a0feceb91bf1055e99b85f482ab000c92f4143a4fe1b7200ac155028600549258156802b005411d801503fa177474c807b1b2a08f473b4143802a055437f87de802b07f40aa8015000619dc33a86791d6e347c3b2872d1d7a492c730889b1d5e096c21781431d06168460c8cf9153a) (q (ReplayFast.packedGroup 6 0x49c617b81ef05c949ae25884b90731498e9038750a4c30c3413882e4a34b467c8d2921ca4bf15342b052598a9a4a82927c7ad1009492e35d869281eb033c0a840ef81ea003c077524986da0ec2912c55f24431e143e3521b85020e863038564872f0e5c00983a0a3ff1ae434951f1809a106c1b38398a3d309a439c827ca3b71e3c3ce51d98a1a13f429b51c78f121ed42af8605091547162398498a3870bf4167476f8ede1ea22d3c7ed0e96169a8e0c109237f196425751bd8cb20a9a8dcc26906020a3a8dbc72b0f8616a28d3c65902120a9a8d0c50b09e9467617b82e689cf143427351638f1e1f9432e515f8fba19728aec6bf0d25455e8ab827ea2b30de42af51578bfa19728a9c47309e5452623c84f4a26b0bc434944e989fe13a2895d3110661440e16b8692a1ab194435550cb85ee0cc2858c67f0bee1972844c7ed04d64acc16850858a461aaa821c25f0be540f613582d0a02b1974789d30b0f8d3c4678587969e1b0b443a38f0ba6161972784c54f0b5113a623684e89e0f19443574f0580ee02bc0554f018d22108277fc04d01253bee1fb92b107f539ee05e8e7a9deb1bac3b14ef1806a0204774c8ef1dcf49d43744ee3880a00e40424edf80660edc1d38edd8286019a76cc04101253b5600b81529da31484764c47909e53b060b180d502a113b62768d189c4f020471381769d7b02dc75cc047237d0eb619683ac9d270a2407d4dbd87ae0e6a68ec4790a2613ca636c0cf0c1f056c0a845f18072103c04240db82a2497406d84f2845b0f8c03841d1845a07442f8912b1a3a3e4c30790d50232045c8ac9043211231b475e460fa2b204441a5860e9a3b347486a9159022202dc6de90430e16044c0079089259a3af268ed1591a3a3af2748c15d0686063a2f8c2430be13a1e05d81869a63089c34947d78ca61a9a2f8c1d10be23e1469890cb0232045c89f903d210a31b43eb436f86e20dbc3154d31a27e08b40e88111069602ec69887d7848a45222f8c22d0be236f489f45f1845a074405b903d0be2432c089913f210a091474391488be309148a48d1d227d07462f8822d1d721f5c76081d122b13a0e2e886a69aaf02ec1a1826483a30cf46ab81e522064c142f7901522c600b40e89043009e3a7c8af81c3038e080c01387450766383624b839c83a30cf46ab81e522064c1480a802d0bde458c8588e9f22be014c0e89089052a3a0c706870d25121c3c86a92b70e2a1bbc03381770886020a0e8cd5703ca440c19e9305202a42c476481d10e61383605d815f04ca0c8411191f7038d355e19e82f721623a4474982511aae410c636908901963b4480a802d00ca34d436e86df050a1c243758081010605140a385b905863834190815f21a93b468218c6d2112032c19e93051b62440a6abd0b1005e019436e87091d06355c8444e83818e36447414d57805e019436e92751aad3b2601686fb0dd6020410181c29a8705740c347d79d7242c41168f931d82456405b833d1d0e36f43eb82652112410c80a8203019600d46a14ec7879a01ba760ceb90be23af6124915c9d73090c2f84eb7878a0ec2759c0b125193abe02c816901553aae29f818e9d4f0d1c3494ea38ca21ad428d86aa9d3f00b41dd840f1d37019c3a180829d331b9c74ac78308953a3e0b5810e9d1317b43494dbd816e36f2743c129259a003c3854e8382d20cf414a83209b7b010c6de4e7f8e3205d2730c4fd0da117c61168e61225517a62f885e90d2539ee29f818c9cef1adc3544e6f82da0c82734c32704e2479a730c2470bbe454a72ec30f015539560b691ca9c9305dc38c86ce9c6f0d741d247d780ae04f43eb4e2f82ee020c713c6eb0e2938961b4839c9c3f1bdc3764e1ba57205da706c6df0dc61bac38c808302ea14048cb4e0584d60b2a6ffc15900c937f620780829bf70f649284df9850a0c82116c22d226a090c8ab4df5804e071a6f9c6f30e26039c0ba8df184fa48a43a7832e9bdf068c0e34deb81fa47743674de7885e11a26f0c5eb1bbf1794349422d847608f4895422b845a08ac349434186820b026edc6a50ba9375614282b89b9f0d941cc4dcd83923726013839a9b7b04c43854dbb81fa4c640a346c581d21b143794d95803207026c8c2c30289362e0d181c89b074adc0344d7f86ca0ec26b9c0450e1535be32886a69adb05a46b2c0cd021d08ce01a8080845f08cc348822e9ac30d941e2839c9abf1a941934d5b804607226abc0c701f9354e3c984e29a9f4a4c6f24d4b81961bb437486ef25261c2438c80fb028a05d414282c306560c826a3c3650739350e04086cd8d9a1bb269fc0bd031134ee33f875506610da61b583690c5534d6032926f0e6134c60af81869a5b1ad4328851b0d4d34a6021870a8ffb1e743d685348ff302f423447f7816602423fac65905590aae32c82a485470a8c30e82aa8fe7032c08046db8cda1b6a3f8c63f25cd1fbe02e91d88fd70db48ed47e98cda4a8a3f0c66d234d1f6602791e88faf02dc93043c980ba0f223e9c67324351f4633992ea8f9f000c8dc47cd8cda49223e4c66d24411ede33c91f08b5719bc2d545a78cde169a2d4c66f0b51169633785a48b4719bc2d144e78ce2139a271c67109c5158e31785628acb18bc2b242818c660a0213fc63304fd0a0e3198282891f18c424744938c62124a248c6310921) (ReplayFast.packedGroup 6 0x43ee02d80571f0e43ec0f4913690bb43cc13e485990b2038c42e53c580b2015c9e28111096a3ecc33493cb27a34f3c9e88f2b00b2015c9e9c1131e814f4602c93cf00ae3d7a9e7d3cf022e046481253cfa0624f3608a906ca797005c00580f0a793045484c53c7814e026c2de84689f67029404d81889e97016402b8f4b05123eca84dcfa92136045482a53c5898620229e1c00b003217040e45029822e046481453c186220bbc1aa536fa6de20229a5d34b15bd4efe0b98f5ea77b018c7af53bb80b6015c7be912f03d243d29dcc1e703ca44129dbc1e710194ed602e80571f4a4ece0f39166a763002c9d7c019038d4eb6347933ea7570f8c03a53a98dc61d9c1dc83a5274f001403353a58c4a18a40d753a3840207ec9d0c271273f0bc4173539d888a360e6c1877ea7370104056806e9bf7011c6fd5399887a0ec29cbc58124993a0e3598e82a72b027c6ed539386ce0fca9c8c0bb06864e3e29e818ca71b031c0a3538b8ca61aa20a4c4df02914e260578090a70f11ec1ba862aa70b0fbc7684dbb8196044c6dd5383815a01c29c0c17326ff44ac331537d830a11742a4537b88720dd41fa53798e561f0c2d153778f861e629bacefb084d4dce3a5872ea4c30bbc930537192fa22f407189eca6df209c071883ca6db016c0ee801f01554dae3ee87b50abd4da62a7855319494d9e33c82ef0d254d962e6864f0d4d4d8e23893618cb218aa438c5b510e1478e36091e2a69f010c928521b870a486c24786050c121594879827ea4371e343c887b90e72486a9a2c607050148961c291af8a9e157a8d6c1090cb2130444e51818bf617f49a7502f8ca60c549a2489d88f213cc81584ae90e30e0c2af485782be37a2429c385238d21162a685b50abe10443bc87ba908348942d1483b89fa14342714837801e2272419d1811f560edc8c3482f8c6621c2412cf7d22760edc89e480b8f7a1c940f547fda1520742105c0df0501074641781d10976082c42947418c8a154c8d744258c9e1d02147c2f70d51074610581d110a5083e0dc856683a312d40e886730146026442284bf041e20cc234420f907e140c3188825041e1ff441b807d00ee00840068443107616f41ce842483a34ca4147884110ae01f403c807b03a2028404c801d001a137c25a84c3031203b4412902f1015404e318924290af007c0ed483380fa01dc41983dd07ae108a419c07d00ee0084006839d08461794214482da53614da105c82d104a082c4199349108a2104107863f0c5a19cc9ae883b0a02197a427c18306b120ce412820b108a20fc35f883326ba20ea419c20f04de18b433985070fda1d2c42781f310660bdc183885726b2210423691b3235a142c2e186ac90b71e3c245420b904a20b41059349108213f431686732562083e2d9884e8417216c416863f0c5a19cc03b807b107e140c414865d0fba48a43ba8d1f041e082c809535f8fba48a456f485b90b64d7a9aec5bd26b94d7e8548824a6af01dc03d9333045d4cf62b090f38f721cd2854c2f300ee01ec12f933ca0cf09a413f485b90b620ba817c07b00f2213c0f99067205e044c8545075837a46aa3f0c62d060e1f82438c7331a3d216e1478203001a007c0e0887126ae007c0ed807b10b643f411e90f290e34d5c00f81db00f60cf442d90751059217e3ee92291a3d216e42d81b7037a217a42dc85b037221c29aec07d00ee116c213535b8a9e15829acc07d00f2145c27b535783e6213a83ad10120ea0a24879535588da12329a4c07d00f24d229a9c80b1052038c41f535187ce16a29a7c48d269b09fc9a5c7390f214d2623984f8a68f00b403253458d6e1aaa99dc5730c550a3e147801d01424cec087534385e64d0603b800d00f6007c99fc1c7046d4cf62df8234a677130c42953398e561ee42af53378f86169299ac2372667003400f81c689f701f403c84790a4613ea983c6730ee920ce3399306851f20b441780a1003a043c9998833096e0a3a999c4a5095620bc07b86bf266620b42cd82f7060e1aac42b533384de09ac433532f88da14348d94833a65221022cdc63f265d0a3e07b863f04de18b4339883f106611b427f82f9051e1cf46cf87d50eea46542cd884ea41b483440053318c7e09bc997c28f0cba1b6636c87e6a65301f403c932788f213e2991c27f261f1ce4987531f8e862ffa98ec2f304be0d6298cd1db09154c5e316865d0fba1ed43ba85ff0ac14c3e3f3865ca61306940ee4a75951e2a041c18a74a48719b42d985c524854c1e2d981f30fda4acc16553058d0e1a04981c1ab035a18aa97ec62b035a479a97bc1950d853ade1b28eb6a5e302ec1a58264a5df0d8c2b583aaa5db15ac1d452eba2920fea973c16505c20542970c6410d354b6e05d92d982be02aa967c0bb2593058405552c7842a067c0ff52c3a1c2459c8ba815f06860c82960c04500dd1fee3fd87daa57b46a432e52bb8a9e159295ccde9015601e48f3519187060f9c8c852b1a4ae467a76ecedd07494abe21e86a6a08308f4120904086e312841b886a70b060ec2953c02d0802020a952c4df07d14a8e02780f0a543032c0a2529b8f5a1e7294cc0c501963f2a94bc053038d0c260628308a52b1ad4353528f816a04e4037528d8aaa4a2e32b862aa4fb097417985c12493023411a502b886a4922813d02b0942409a93dc2e103fd))) (q (ReplayFast.packedGroup 6 0x1bac02b805d00b23d14062805b1f06020c790841d1f6a105c82d8fbf1f220d7c977505b8136002c048805b00ba015c7c1821920b54f9e04d800b043a0242977c19b0d8d45ee01a8082a0c304ec02d805d00ae3e0c052809b030e0d2c82dc23d1f39410601a80e8a06f029400b82d702a13cbe00580190456070270fc0351c3d3a9e2d9865e81db3a9c0768f2f206e410281dc4d51f8f11c424c4f2f9d4e4f9a076cea701da017402b8f2f1f4a3e8c1da8fa69e5f03b475390371e5d3d8602e80571ec23d9c1da8f629f1b0ed47c34f259e4a0ed478f4f69847a3da27c4c05900ae3d0c1da8f489e5f015c7978f309ed3090c7c64ea79f8e3e24753805d207617747b49186a07740dc81d4fc79f120eec753805d230640dc82f4fbb841a02127c4c05d01da3a9c8bd903720b53d963f186629d4f0ee41db80ed00ba016c7538f65227617bc11e91649d4f03b41db83b91f1204d47534f8981da0edc1dc93f31d4d3c9e28787a70e053a9e7dd905c81db3e2400b800b01da3c9c7e34d3181360d3413285ed1a610d361a68ea69e4f41841dc8f26a0c34bbc81d50478692061a81dc05b00ba40ec11e824b208e177c83052efa5de3e2236bc6d70cc5502602e80590c4a501630c84ae9f130ecc00d800b073a501424b805b1f11501e2f79044a80b017402b8ed5092e500e79590510772414aa00c61d095d49de93b8156a7ff43cc2b350f9a7f6017402d90f9201e00c49fec20d17fe1d0c03253fb84a2079c9ea47fb8ff60c0a9f5c2f102a14f2e04d800b01254eee04d800b01214ed600d800b0c6e0e729c8c01515354d5627f9354a61f4c3c56f5367a1ca0ee487050eda1d60ee487652ef892e04d49e540ed892e04d407651858bfa09fa799c15906093ca625d93c49e4f015c02d8f27049608f479985df1e51428632e860b0fb5410602b805b0bde17748208f28a0c7153c2d78560a097198c40e476d8cc60efc3b687e4a093179c81fc5ed0d260d1c1605037826a4fca819c2f322b9409e35f9366a04348a41414fc79f76016c81f8fc72092177c12590629f8f016c11e903e9f7717742f78fba9f8704ec7d94fbb80b63eec82090369f77092c11e904a9f1340e42ee824b20ad3da602e805b076e092c89e4f65a3063d5e1db917e90f344ec0f391648ae34ee49dd41c580ba016c89e85ef2769063e1d9805d00ae006c005818f038a3e949ec85711c1a41422b8c1c500ba063c02b8fa5230a016484b805b227a029406f8115018a21e436e92751d2645d47ab8571272204fa2b8c18f00ae01740e28fa500b2425c08a85709eaf017402d913d1ea308f48b3487980ae01747d28059212e045402d913d060a4ec488a41c590f20eec0c783b3278a017402c81c502223d447d9880f2142045c8754f51838a044443c818f014a026c02c8f4b0312207a7a5c119022e409a40fc05d00b241bc08a90329037153c40bd36b0cc5071643c83bb031e110c1d9805d00b6016400d800b00323d2c2b884b7073a3cbc850914d027603148758de50df6477437586e3060a4aa488f916f038a080c1128bff204115c61dd818f278a207433187dd0fc61f6c3da87c12346205c2b888191036170c2e6881f1e9b18ec34c45718c7a15342b8856303ca203240dc05d00b619542c5854b0abe16bc40d4f4b826a2022720c22704c9221632a859490f3015c0c7805d00b63e0c125823d1f86177c7ce482382760622407c135092e13520c7c4430772208c35f85db0bda0ecc34486b31c823d4443c818f101d21e602d80571f11063e23c84d700b2015c43c84ef031e3d347ab8f4690f3029402e805900ae3f1c257856b0cb219541938f4b10f1063e00d800b031e12dc1ce418f89ae4f14052809b00ae13540c78497110a3da47b28f5786c64bbc72c83e8910b22144044f5385fa48b2442c0570226092c799480f876a0ee42218441278a029404d80571f463eec7a984ef096e10840c7880f110a05cc7b04f5187660ee41da88230d7e1acc2ed8e4100b6015c7a893fb1f013d4626b80a501364f5c24b84b7031e3d44125805900ae3d347ab8f331b763da27a8c05b00b2015c79d8f511e4e36ec7ad4f899f1609047bd4e41814e029402d80570a563e241258fc690470ed41dc8443278a029c052805710463e8c7dd8f531c8214ac02b805b27d63e029fdc24b1f79390600b800b08e6390424c53e5814e006c9f253f3802e002c0754f5380ae0ed402c83b91e860ecc26a91cd022204d47b08f2f018a03f437d877127e6135c6dd8f5309de3edc9fcc36307d14fce02b805b1f02029c052852b27d709247d6824b0d4a3ef2411c8231dab0ecc9eb4af9814a3b52411c823014e029402b86750cee14ac57c482387664fa49f583b5278a208c9f953f78fba4fd6914827ca7e74f149f8c4b705814fbe0dd8d1ea6bf4d7c33148238c6e1a4c1798851104e208c33187dd108e1ed49f6c1bd0b6e159a9f5c3b927cd4fa600d800b0b7a0e6a9f3c05b00ae4f8e9f18f7c9c3f020c70f80e8a7cb16f41fa53e3849608f47d585df1f2d4f869ec8fa4a7bf0c048bc420f8b6e083a9eec0571f453cbe02e8f2f27b70ee41dd905a9e5f017402b8f2d9e5e0ed479653d180b2015c9e853d987720eec8bd4ef59dea020a9ebc01b00160e726f8c2691be13b7e1ae8edea7ab017402d80571f0644de87c81e92265) (q (ReplayFast.packedGroup 6 0x477437586e301060c142f793b11ffd3756088852d17bf03145ef4d4f868e05d41db80ed06f60ecc25e8dff1baa029c04d8469276a0ff40178003018a016c2ee85ef1bc23ccc6a790089e67016c00c823f048208ec8a5912d05aa08026eac05b0bba17bc6ea4dff814e026c9e384690006016c20e8e6b0bba34c46ead14f048244c21a3c17507720edc076802f00060dec09d811107663d4480783471baa405c03286f7276243ea6eac3b3076e0ee47a88df32762405c00183050dee443a1a3d3b1018a0d1c1dc805b20223ccc80143478cd20ecc1db83b91ea200bc00180c51baa37fc1a390fa9bab19a41d983b707723d4400180c51b62405c954910f068f3efc2f383471ec6080c6ea500f8772031402d90cd276236c485f4f51a76a3bba1bdc0ed01be0dec9e8811100ae05d402c900f1e820ee47a893c8a01f03b41bd8115201e015c07680df06f64f44088817527ba0ed47a88fa6a01f403c1d9902389624f5a807c37b022203b406f8fb327a13d462a18fb29e43131c0c3457187fa0e621bdc05706f6016c9f141d5806a031404186ed25261b2c0ea80fa86f705d41dc805b06f615c48a08305276244622b8c0ed005e0dec03285ef276215c21bdc6df06f63c847a880ed02ea0ee402c9099018a0ecc37a86eb005e006c005900f07324f2c2419041203d403e1fe841b0106407a7a8c0ed02ea0ee402c9099018a016c8a086df0dba00bc1d9801b001646241b192f725de44648ad839b27ce4f0c2134f2180b23c842ee85ef213a09048454f2181da1b74419d27526490dee0ba83b7077245fc02e80570bba17bc419824122c905d602e8f2106f605d49ec900f230505d6076805900ba0dec84b8f21022a016c89e800b003205d436e8305038e44520bac37b1e4203b402c805d212e045406283b302ea3d4481182f70a8a3b140b8805714aa49d438480fb050a411c96182c327d21a4c81b92a12165411e02e805b047a44f27a8c37b00ba016c89e8f5106f605d481180a501360d0c0c6502380ba016c89e824922e9403e2ee85ef230e09048b34fc1805e1bac0414e938136002c20e809286f703b4790817506f6017402c8e93022a423c02c805d00b6045411e90829f6b08340404e939e4203b40ba837b00ba4ec47e08669027600bc02c80650dba49d480793b7211e03147498fb522d9403e02e93b10cd20dec017805b00b2420c89980c500ba016c7e080650dba49d4807823f228d403e02c805d00b6420c09d8fb59f6a3fe614280fa9f6b0cfc15d481fa08e1a4a404c0a5013604ec2a1818886f70d2c334825b82760b020bacf2101da01740ba90e104b6436c1bd93bb0452017470e805714aa34c237bc5e71a610dee02e805920de031402d90c901be207c01783b30036002c7fc86f70dda0204041820307fa365485e8305032a1b7c36386f506f603a4875848307311bde02e805920de031406f881f005e0ecc37b80e909064f5c2f790eb077643c212dc0ed02ea3c8402e805920de031406f881f00b6432495486dd0dbe1bd4375802f076603a4241825b21e22024875838106fa020c9778ff921a64b7497b90bc9013017400d800b07320ff420e80831ff1096e02e83b30036002c22083bb073a43b20bac17504b63c84076811900ba016c02c880922a242948b98df3818a403a404cf2101da046401783b300ba016c02c83bb031e05dc38b92b70dee37cc9549083101245326f9c05d00b245bc8478809a7ae031424180e8831f14b40c7425b84a205d479080ed0232037c02e805b00b2015c404813f20b63ed48a890a5216a37cc95082c320460cac19e825b231d408e02c805d214a0464017901700b20174852805b22a2029404d8305224a099411292c70406408c8b080812636352c8c74df3818a0464017870d0e124adc37b9293060a039c74988ef04d237ca7dacf2101da04647da505b9e4203b408c905b1f6b3ed46fc505b802e017402d91510492090c8c792e722c1405e0628158a01f05649544fbf8bce3a226fcc18f10850716052809b002e002c9f5809082eb05d46fc81c49e8b020c720c743255137e602e8df90bde08f47564df980ba015c52a8de0838b017402b8a5500b639b46f041758766029c04d8fbf08d20ff479080ed023200bc052805d00b601640058019038a3d142f78e412106403c899808321f205d4376832b065a4a4c0e0914711de0bc46fc4e418bde39049d88fc09bab37547784e41823200bc02e80650dbe1bac041823d202d353e0418d4f0dd920860628de4838b0ecc7df93c71e4203b408c802f038a1b8c38c817506563904410868f0d16017402b8a551e5e3f02720c09b1c813f069fd805d27aa3e460f2910a838b1a3c345805d00ae295404d8065038a3cbc7c8834d1c813e469fd805d1f213efe79080ed02323ed625e88089e8b3c840768119005e1c5c95b80650e2a1bac02e805714aa1a443478f450102080c0e28f631b2a4fec7c8d3d5060a442a6cac00b1b293d8e04d834d04c93d1602e805b201e4aa42f790169e43017402b80ed00b23e947a280c520c23d8c08980fd25261c5c790852d00ae017402c8f45022605da5efcbdf01f93c8602b805d00b23d140768fa520c23d8c062811301fa4a4c38b86fb07663c847e08177031f14c40c74f2180ae0174053809b08d23e4401a803d1e4210747da4f9187fa) (ReplayFast.packedGroup 6 0x642a08f3b1e6e3d0c6fc8f4908d23a4c1fe84151e2e3d1c01a836301061ba4384875707d2135c57c8f35018e051412182c304023cf22a0cfc30d1e1a4402c80570d92037c02d802f0772150484393b120f641c481483050dbe1bac2a290911a623d8c7f682030101151602c805b047a421a2a0c05900b620242a086c50766016474980a7013611a41fe805b0bde4ec42ee85450ada07940f4907c8adb0464017805b00b2019436f86eb01063fa41258fee8a8b0464017805b00b23f9c8398f4520ed150602c805b0d990cde0c7837b02ea03b41d983370a8a0edc2a086910ad9150637b854100b2015c3648dde8def01649da8dd68adb150c02c805b0ada1b1683485ef047a41aa2b6c3b700b601642b686c50d9b42042f7823d21191b1602c805b1d263fa42f7823d1fd515b608c868f005e14b402c80570d92016c71781771c4e0ff438b8203256e01947b18d950ada079c0f490728adb0edc02c801b001649ac8464545831e0cdc02b805900b60efe79d85ef047a3cfa19bc18f066e016402b83bf27623ce21dfc059031e015c19b83b306f61b240ba819b276a19a407684bd20923cfc02d8f3b03c620342588858866f0ecc0ba818f033601641bd80ed01be006c00583b90cd20cdc8389029077e131c1ce43bf831e05d402c83b90766066c9da80570d920dec1df904921210efe0c7805902ea0ee402d93b7210d0cde9da854527d2016409d80570d921b320cdc0591f120edc1dc90a2831f03b41bd819b031e0cdc06f83b30cd240ea0c7c19b06f603b41bc818f0cd20efc089881d0eda0dec334819b01da0efc08980c5076600bc362852d077e03b41bd86690336044c06280fd25261c5c0bd832b05810efe1d9801b00160e741bd8669033603b40c7856d0df20de437b83bf0ed61f8c82546f781da00bc25880ed06f6066c0c7856d0df219a41d988148adb0dec33483b3033603b42b6802f022a204a2b6c37b276220242b68669031e0de40cd805d00b6015c1df8f871eee1dac3f18fb30a7a1954a04858b0bbe198c7cf81e310c115b60cd881110323ecc258818f06f203b408a83bf0ed61f8c02d837b1012015c7c3866902ea1bdc2b6865d112e038c43a481987660dec334818f06f2066c076881d103218f432e87e30ed60efc0178813a0462052408c37b0cd2063c1bc819b02ea03b41d9801b00161be440e88190c7a19743ee87e30f121dac1df802f102a12c4935900f1022105468e8813103f13fc236848a902b0314362c4d509061b1237cc05b00ae04547ad8f670bde3c9237bc89301c621ca20cd2470d310d1e01a8e2e831f03b41a3811303360ecc0c7902310290d1e0ba83b907664ed40cd837b00ae0d1c20c8fb30df23c6437b8f3288330d1c0ba83b303360dec20c8545276a4fa493b86cd814a026c40f441980ae0ee478c805b1eb60ecc37c93b50dee3c921a3c3470766006c005839b00fe11041d993e9084d0d1e20c83470036029c70480ed02ea0dec0cd936f096a0ee41d993b500b6015c7d98f5b207e3c9220cc0a7003610641fa434781da066c19bc4b126dd066e0cd84b71da9075694d8538838b03140ea419b868e0dec08880ed018a05d41d980a70136015c6a7882103360cdc23483fd082e071478f81d58d9a45ea0e2c3b306ba029c04d8469082e016c02b81c51e3608f478e41c5814e026c23483fd00b6015c0ea8f7b048207126f9c05d00b236c630988398c1a12ba19bc11102763d4429684c71ec20d7401e883907fa105c02d8057066e3dec0ea8f1c866f016c02b8e2f047a3c6a0e2c5dd1f15066e1a38d4f0336016c02b81c51f3209247bd41c580b6015c11e823f1efd066e0ba8347022203b4062805b00ae00640cd8f851f6e0d7401e8df325121bac36392ef032a3e4c7ba81c524f607fc7aa82c325410716101821d01023c8a0cdc37b1b6205d41a388211a9e04ec08880ed018a029402b83631bfe1a2c34783371eba07147b0803d1f020c841428f2f03361bec47787311e9d066e02d80570d8e3e347b6819b032e3daa7b6c05b00ae3de40ca8f6c9f1b006410f81fa9f03026c00582f101213d8602d80571ec13d7634883b3014e026c02d8057085211a42638f5d1ec33e0411e8f9a9ebb1a442148839907a0e0441c4dff86f636c41a388211a9e37fa7a8c0571e67016c7ad8f25847a3d726ffc05b00ae378469e823d1a8936c605292d302ad20860ba8347022203b46d880571f7200f41ae8821018a37cc37586f525de1b1c7ca81951eee03a41c0808325ba3c926f9c6fb01f936c61a3837b02763d8408880ed031e2f7a6a7c17500ae0d1c2f785df1a9e36c26ead1df075536c67e283b51f79353e0ba83470bde092c410c05b00ae3e347c0434786f604ec0ba83b7068e20846a78e931b6217bc86c4db180b63a4c11e90c69a9f20841a38175076e03b4017837b027604441d9805b1a9e431c7fa93b11be642dc1fe85ef218607a49fe4d4f868e17bc410834706f605d40768d4f076637cc20a83fd027604446ea8db09be7029c04d801b001611a426383989b6303146d893b12171375601780c525521b746ea8ffb27620d8c97b8ff29bab4aa47e086de9a9f20840ba83b706f604ec11e90d890430d1c0ba83b701da04446a78df31baa20842f78e930bba092c8b848218766029c04d846907fa37cc01788210df6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c3f88cce9b1f304466c87f117a531067e28fc097eb18cc61e8c411f3e2fd25d8cfbd1f863f14044821f028219dc0f78fef0c1a1a4c1798ff30c9618e431886550cb219445d88d8f1eaa3e1c4d68f5b135d363e4d48a111426363c4ca4f558b5e286c50e89ad1b1e265a5d8cf5517623e1c7c08f5b17f93d5662a8c5717f2316462982d1175d2ec62d78c5f18ba2ec47aa8bfa9fe718c43258f6b0c7226044be8fb313053fbe7e284f11f8319dc7e0868f1fd13f062f78fc09fdb05cc4554feb8c6a3fa698182009fcf06941004fc5802208027e1c09d1f7f080401181509f37191c3554d9d819e03ca044c07d07de3e6410f842b1f7a13c41f8867707fa0e7404482171b391fc617c87f09b3b43546ce4ee582b606326ced2d70be5022603e8f991d82050434986350c2a18343558ee501123e6c12f8201034a0ab44d189f513e626dc4c78d8f85fa1fc2044c39d07663b0410182010032008c05580f302b6363c6ce803501c603843a280890dda4a4c7df4fc18472067c0e34fbf87b203f46954ee580fa3e64349860d0d56183430a8f991d82080400c81a501560ab40ad8fbf130a25bc4b683071dc214c47724fbf9c3209247034fbd843e13c41f783f10cee01f4178814f03f21a4c7db8fbb9f223ee6014845f0856014c6dcc261047136766dc8db70a6236726c7cd8d1b1e14c46b84fb78c1a3de27d9c5af0cbd087e1f783f1082e023c046821e9f272dec7b58f9316fd3e7e2d78f869f230534055421f843e3e440f783e51f2a215631989f10cde21544f64f9b8c1a1aac96885f29f334b9c0b2801701553e565b28b691ed63e4e31788549f2307bc03e83e5029e07e47c6c029112a21a431988911ec319bc42ac5af10a93d5618387f085a317143f0421f843e08647aa8f6105a13d767ae87469f170c0c50d4df3891a182413f42d185a237ca7c3c673211121562a791b685a31a1c31884f1028219dc0f7807d07ca1afc35986b910aa05440528029260618e47c582d11f0d3e2e7c385af1f1326a45088f0d84d63c327c3c9c1143628744d682fd0cba484416748558c62053405588471f0e213433788551ef621427c3c5af109937ce278867700fa37cc34942d18cde1fb4959874b0b52181c2a782d113513e167bf8a1c9f03317c62e8f7f8cda3dee31d865e9ef3016402e84ae9eeb495c3314df3a5ce183435585f30baa15ec6f98ec1095d37ce0fc8df300513d5627886771eaa3d86011814f04013d5610c92e71eaa17cc7838f630d0e18c40a081ef00fa0f9435f86b9104e00a498181f90c723dd47b087ed0eea4acc3a587dd1ef219742d4854f17113dd67b68f750cba1f746cf8f790b5e2ca48e18b8a9ef32cac8e18b929eeb2e242d78b909edb2cf42d78b3a9ed719cc3378b2a9eab087c973807d1ed61a1c35985d5104e3d522d3c66f0b4d3dae349860d0d5617542bd8df301563d9e0b184ae9ec719b43378b929ec31afc5a0cb3f167a2cec5a083030a9e3c4c2d44f5da6160c0a7adc66f0cbd3d56014865526050dc625383709b7b014c6de47f18ce61fc27a8c68d275921161c188449bff189c6ff4af98b5e2be2439c07710e53a4605d8e909e9f00dc7dd4f4982324f327a3c5af24493d1631b936289cf13f42734745805a1d123b6c1390ed91be60b386f88a8302c42a04f438d7e4c7279fc5af257537160b48dc49e7b0c043e44d5f82da357a79dc0b3012539ee0b08e7a8f6f0bbc3db4f398cee19e492e816502ad3a4e35b8e928adb15dc2b64f378d664d9279ac041270513b60b384ec9e671ac49094f1d8126013478e4f2f87ee0fd42398f2586ce1262791c01103f53c7e27a862923cd3c760098049238a0fe278dc09f03f6009c1fa4f198cda1caa78bc61d05c93b5613882a49d270c549c54e77837216dc92f4e418046003c0e34e2f8ca239da6ffc2e705da0bc468d4df98c520aa26efc43f02da1a942954d958a4645226a7c6b50d5534c602780f294e713fc5394af9870e4aea539c50713b5224e8f3821523e921d61c3838514e521ce02b80ad239521860568ed890b3256c4b1838712b9208623984f4903b059c07a48198c560da440ac5570051106631d841890271afc2f9481186be0ffc1f4480d8af64e62404c1a503f51f5e89b81e71f211db605a93aa8e130c943eb83208df310dc277852a8def1bdc37c89510376258a37cc1b7037225f237bc935129206f449b46cd802603aa362c169064d15b630c86110c3e18942a2d23303b9150610c841f809a02421edc35d0be21bb41dfd29d07490dee02383db00dd0cde0c491e3030d066e05b93aa831f16d42af41758c7a15349b5865c828b16d48d540ed80b2015c0c7837b02ea029404d8337028a03b40cd88231e6d066e1d983b70dee016402b86c91bc20ee402c80a50136208c83840ed828a0cdc02c8057031e1b241bd817501da0ecc02d8541005e0edc1dc81190dee15141fe819b077e421c7f68fbf0106390484843bf80b2015c1df419b8a8a0ecc1db86f700b2015c3648de107660edc37b83b900b2015c364805b0336421c20f8d31047a42422a2c3b3014e026c00d800b08d20e6c0cd4541831e016402b8145066e37e47a4805700b234ac1dfc6c91bc105160c7817500b6016402b814506f20edc1df8f88828b0dec19b8fc300b2015c0c7817501da0ecc053809b00b6) (q (ReplayFast.packedGroup 6 0x18cc7b08d128e130b0471c469b8c860c0434d40a7814e0fea357c31b0d5d05be35b86a6811302240b787091f19422e32a858a9b7319bc2a9863d21411abe32986ae8e1318cc0f783e521163d844f6870921160f940f786331ec227e42368a13135209ac6dc8a0d0b1a284418190430fba4dc46cf87951c0a40fc17e8a03137a116c0c190029b7319bc2a986411b71422e4f8870913fa3e540f783e52116286c50e89ad211a21bc4e0908f85fa0c0c9088e04a11b116c81e8a06a11711b433886330b1a164c4a589d3141e28744d68a1503760e14135854d0c8249b42b1504395be48ac18147099f2a1acc7838201004e0fec054844f20861c227cac43921153e360b781ef07ca3e347ca508b8402009c1fd4f119e2240fa844c2a7210f058c06a8152a1070c0458f4df38cba1f7491487891be51236304848c8d3b286c4fe82c305ee0c6c4cb8269233e166c3ee92290f2a13a413f80e30d3942069fb8662a0fb345c67b866d20d141de31d9014a0e71f7433150718eea1b443ee920722ad41be21c938707f541ae26180eea0d346c481f5061a6ee40fa82dc6691ebd41562619280a0971f1c9038282a093038c462504786e6009431a86790c9612bc9c38271021d17a62a98d9c82df02242f4816ea08340843ee4f8b93fa11b441d879726163e2a81fc46d107540f6236883b207718ec78850298ca23a0a7f7c6471d0517a621c83ed089e02a405382f10cf23abc2f490291fdd40de2a7863b0fbd40a610c842b001e408e1eb839c8f0f2dd45bf8b9308da20ec3c3848a9fdf0864215830f03f247ac03e802902a60e4c2f68feea02f3d845a34f9f8a9e3e7c2af4fef8cf20bc480486930c26185430686110b2a4e7c2c58327053e46fa757ce830d663fba2f4c67905e2402418781f923d601f41f285f30d0e1acc2f4842b011e3abc014501185ee1fea7fdc3271feb11f408591be9f7f17143e64eaf84f23abc9cf8fbf064d3f0607188b09f7f3e1c06980cd237d3e1e085847d01b93abe13c867903de050468c80d51f0e501431586391fea3fec4f8483983762ac22f4c41b252e08e20b7c0891f7e05bc1fd8367043201f4130837305e219e48f5842b0bd218549cf8eaf107105be0fc808907f6004c0e3816e968319e418e8ff282df0f9404491eb061e0fec00d8373004a004c0798fbf0cf20bc48048239082e01f404680ab168205ba7c0d1a31e792d0617886790d7a400c34988571f8105be1788239011a05bc42b815d28024e7a0b7c2f1047207e40f78b4102de0bdc18e831903b60ae47c0863320223d845018a13095e18e44fc8a11132a14348d25011a02241146079039206a078c5525011a50204fc2608f349f033b940f78f8116ea2dfc5c88b931edb14343fd4b4183f20bc433c81ef01ee05a49cf93a31fe6099c5a086331eda405c7b08a11142640444ca50178c663d844de4f6d9382287450d9011132d2d06772901716823d845c58b8920222c6a5a0cf6d1681405e59e8b91163e2e4c808c3010b35403e19a93110cb9402631a91fe9fff004c0e34fc588b63bea7dfc08907f600940a9816305c605041ba837305e219e48f581ef07ca3f147ff8fbf0d0e1ae431586391feb18cc7b089ed13f23fd450850038d7a15227ffcfbf0d0e1ae431589f10c723fee4fe8a1b1feb3c442744ff38d661aac7f7c60d0d253f160f78fbf0d723e1e7728f869f7f20e4349430f85e201f435f825f1f7a0fec00d802506ce3efc1878fc49fd715e42ea4fc58cf240cc215861508be39749cf430f84be3ef433c807d011a02ac819830f1f8318549cf4fbf85c2054c0ad83549f7b113c21c88129f7718d49254fb9809e08e27dbd1fb0cc53e7e91085a8811302248a44db99b7216aa7ccc2170d2516ae2a985c50b55309617e8c24843f44ac8cf408981121af410f4f93813602347dc4f559ef23e426dcc7af0f8d087e10f8db89dcb18b43188b6a9b73116c2a4815b1f7d2fd60118200913f056c055486f84be204a10fc4f107de0fc433b807d05e2053c0fc86931f6e3e44014845d011a152421580bb17e9022610f80891b7221bc1f281ef1f2618cc44f8a0690df07e40a7868b07de0fc40f7807d07ca21bc7dd4bf580a608e2450c7dd0605227e7b08a0290df22844378bf5113d36e60448fbd07ca36e477281ef02823e4c5038bf5183a340467f8f5d20793b9603e83ef1f863e6486a4db98cee13c43258fea85a3038c45d4089843e0b440444d9d8cde46da5d8ca130fa70bf43e942d18bd60b4242ac63b23550b461f282d103de21546c742d185a210ac1f88fc51b3a3f0c76084f107ca0e7435f8ee51f3e3d5431881ef0d7236e47b08fc117624dc46074db99f822ec46dc4fc18cb20ae27cfc3e503de3e363188f8793023e067b0897c9eab4c141004db9a502303e82990310a6241525d8c3d9027d0b4621583ef07e207bc0a781f905a2303c5d8484d81da20d2168c42b0d160fbc1f8807d05a218c40fc814f08560fc40f7807d07ca0e4c01488471ec22132444c0ed1111363e5b28b69188318bc7b04c0f80fa0f941c98f8c97eb18cc7b04bb18d1601f4168c39d0016014c6dc8f908113087c27881410cee07bc1f28fbd1f863f140448bb11882183434982f30c9625dc5fa8f550c66195432c8d8f1ec233446658c0f179e0b446674f558c66194c6c78f61181e) (ReplayFast.packedGroup 6 0x1af43ee87e703961d542d1832f0b8609442f98231046a119c936c04b0125495e2f483e503de19e4178900924da27c44f989f50c76495c4f6526d8cf20bc4804850713c6279c4f2863b13be495e80a8f088bd30bc433c90090bd2022492b8f3713e227cc337897713b227bc2d8926b8c7a455a92bc5e913e202242f4866f13b225dc4fa89f30b62492e31d9156a4930c0469d51f5837629ba8b8c1bb156929c60dd8a708bd30bc42f491f50d663c5c6d98d8f05ee45c44c08a1b1382265c8cf82690fba1f9c914875504fa0cbc0d8924784a208c2915c07d1d5e0fd400d80ab1af2119c11a8f05200546062d885af186537ce8c08df2a44b16c42d78b56a4271afc12f914d046208d41fa804b1be9484631d866f0c62197a8ffc66f230d47ee2d885af193947d604491711436283c50e89e30b6a470e3369186a2e318c42f4808905e20f9433791c323b628448b889e4a3b716c42d78ca8a2e31e7439583870ef21ee420991711e7d470e3378089236f45cc8c351a9870e46960c791a90605461e3188f74a2e716c42d789dea2e306c403f8236a2df1714885515b8d7a43c28a6c42d087217ca80bc481029e13d27c2c1bb24bd211622188449b1f19e41888ff28f6f18743db4c69885a0fd22f4c1ef01120bc41f28c691f0a17a2662c38702e917a679b8cc50bd231046c78cd9191a334c2a6863d028a06ec5484d8f9882278c1c385b514363cdc6208175142917a679b8cc50bd245bc66645e98c66277c2f48a0c998b363c8a68631198a31045ad8b8d070e16d40ba4f858cf240226d9c31b0ca61aaa662cb57170e17a45c24c6983de02241f290170c6636cc7c28c41191a336c2da866d0f3a1de48a78cd9097e12ec6348cc50706456a8a7c6331efd3e163198c8919a233342f4866d0b62332c6ce85f90b1a455c6674db3a02e07bc04483e522e231043198f85097e0e5c26180ef2502278c1c385b51b66453a7c2cc410c66278c2da8f85143545c680b81ef01120f948b7c9df141e18cc33785e90b6236743ce86050f1e122c1c089cf22db163c50651578c66197a2f4c5b10bd1453e8ed8492a02f07bc04483e51ec6363c3189157097e405c261914ea2b7110c208514f9b1e2604318914f1ec21e745ab93710f1e0e042494f9f92ea25f41c38f9ea2af0f9404481ef229a363c3189157170e2e4c8ad8b5aa2af18c48ab51618cf209c49465083a1062e4a8adc5b51efd455e8a78f611efe2e2a8a8c36d086a0fd28a7c5b118822d5a80bd017169545365c48c4117213fee03e843921f539a60a98e689e2f3c5c3554f798b5e1dd27b3c27106320b92044cf791ff602a41fd837305e202248f58f6702ca05a48a5d40123cd3d9e17880a907f60dcc8f582e505d218747b34ffb85e202247bc822b1ff60ba48f3861504e243c435983269ff719e417880891ef208ac8f58153004a09e41fd82e51d5e3fea115c2f10cf21afc12f8231046a3ef411583fb0c2a009417582e5228f05940a94f7981120bc478f814d1ef2443c278914700b201748a582e5237e0c9a00cc00b00324cfa8a5c2f11e3e017402c84f12801451e03e808907de0bc478f814d21f544de337854f0b5e44d68e98560a2671974898c26927ed026e178845b0d7a400c87886150c1a0b9487d805900b6026c0c3832702760aa2896c5af1efd44ae6bc8029011e08d2887c3ef05e219e403e903304be49f43098231046a13d4047814d275e02aa7bcc2f107de022403e8b410d6643c4309860d1ef243ea885c66f0a9e16bc9bc50fb9af2492405550f98caa18aa7a4c09d1e9143c633c9134a07719d481d4bf595be09fc1348ba08ccb199448d84b317ea3e547f390db014e47ac23884b71e4a06b48458594a083410432e45a98c0e16a2876c62d0cde43ae6ce86d10bf23c2a866d22b0cc5246e0fc807d0cca029c86d919b12353c9603e802901d63c9248dc665123607e418786370cf20bc434986b321b61b1605391eb096e433436250db80260e5404790d987f6113c21546c581d61b12866d1eb004a09e47fa83fb273e42fe05483268d8b01f424c8367005209e406e8ff50d8a4e7a48dc1f90cca029c03e90cd2336246a81dc6510c55246e85f866505c218dc33c82f10d2607e40f786bd1236056c0c68f4982a6027c01283fa923718dc34986bd20123fcc866903b21b20f9462090cd0996050405391eb00fa126420a836707f600a404f80d5095e46fc25b8639057601bc50190db0cba303c3ee879512363d249df89bc923724b4273891aa1b733b46898beb18ae14349ef503b8c6e1a4c35e90091fe640ea86cc0cf21a712dc075503b82820f9450389fd143a286c81d84e6a19b003c00990c982a602a41fd50bf8cca0c3a7c4c7c70f0a46ba786c62d0c5e2e22265c3910996033c24c466588e613d485f86370cee08049818639028207bc1f2866521923c346208f889e1b286c78689aca1932604620897ca18f1acc86a50c38d623e6a85fc3ef07e201f40a78fb908e6002c265884ca17b0c0410f488b81da222a265c3910932132c0754fb9829e07e417884731f2200a404683950856126405f8fb8a16f02a408750b585e2029c74186ab07f60b7418e83672572023422f842aa167009400980f0a14b037c13f50a384d20a02053c01b014d425e1288334a12318cc846c1ef1ec13c262d78f089f1b))) (q (ReplayFast.packedGroup 6 0x1226138865705510e8642c83ef07e2006433c83a10912116c80184cf160e412c84681bd09a6286c88789c089a716dc35e845b00fa0f942a790630f661ef43a587290b46170c2f98251042601fc21583d7073a002c9c189c3138a163480a89be899f0f9496393af1302259c50d85b7037a133c26989d32502486a9d7c32b0d7a116c80185af0a9e4ebc9db84cf09a64eec0de90630f661d2c2d185c3241e17ca9ddc9591152038c37b921aa76f05c44b481bd20c61ef43aa92cb12994ebe2d78983130a4eb43e387850dee418a9d6d0150b1a25fa98cc63126314b1e25d8a10a11b19e44b4910f12ad412e33c8983221e25c2583c9bd26362842244c3a1003212245078981140e28744b38a1b0a0619b40de85b7258e0e142c989d289130e8400c83e509120f94583904b037a42342818a0914164d8e2a785af0b1a158450291338f661d2c80a508d837a18c489b504b8b5e19bc318896b12c2140c885872b0b8a1ee47a3908c960f16bc3378631130625ec281872b0f72164c7a38972891319bc3188a031422284c4b185030b661cac3e18b06874300649b1904b143a259c507866d0c7606f42db91870cba1f743da9229050609f424483a0a26344c48cf504b90b20fbc00c807d275e412c9da845b20061af44de88472639412e9d7936300324eb482593b70a06282c4b089930c7606f489953b78b5e19bc318872b0da21ee49858f47245e42349d8c1bd226d42364ac858f12c9412e31883e5211a06f489b85031376409c930830d209618344048ed5055e0b42846c63112ae2584930850321194ebe9b1885900324ebc22d900302e24ec49dac54f0b5e198c9bcc7dd0f6a4de29d8ca1312c618ec32e87e70eaa4b2c4a453afa75a16bc33791870a06282c4b0863b037a19743ee87b524523cfc2448282a75b19bc3188a031426258c2818ae4a6c74d8c4c0538382fe48129bcc6f70ac14d8e00c897d12a24de49b19062a6f31ee43f19377860626129b2c50312f54d8e0dc89368e6716dc399533f81de368298ed37d2639412e93081ef20963c2298ec17f01551e4622d85488e0f1e44383811ca63718d48134b1da45e467c58e4ea78c520bb2572c63b1d4d216600c88590d663cdc6d98ae513b225744f889ef131e27b44bb85b1037a154c97bd33d25354bbe32386a6a5a719bc319910b0da2170c90386a70c8e2f549508af0a5a319148d54ff38c8a18bc32f4ae5803221643598db31e6e3fcc57289e312ce28544cb8891141e0e1c0de854d04d221742b24ae587ca1acc6d98f3715ca21dc79b86b325a64aa42a7895b131a27940de82690c8e4b4413e52d38cde18c44ef8a0d1422141c96952a98a0e428a572c87725ae4aa42838ae50c7a2782954c8770cde18c436890a3240e4aa44ad52d78cde277c50689950a0e19148ab4ff38c6225d44c0897d0a0e16c47f952d1a5a21cd26c7c2ef1b1d4b4e2a9872b0c8e4b463e186a70b86168a7b1cac5157a33145634859803221647b1895d12ee27b40de89d90a0a27ac4fa89f10cfa215425d89f290ab153c42a4f638a0e25d492b850713ce278c7b184bb13c93d8e28389df0c762b96283895b037a153c33e91aa90b3006442c89f512ee25744f689f10b6619b431986d10f0a153c0de856090b300647b1885913c628744b38a0f0b722b92961c38725854b1e31886d10f0a15942a6858d14294b0e33691d4a57716c48f44fbf92d63efc4b252b98c7a197a7c9c9e7202a278242cc01924562164337863122e61cac3e183e51f26484c5098a11160f40545834f938cde45cc39587c307ca27944f390150b1a278242cd1730c62256c4b188591f254aa64ef898d254306f494dc26904f948ae33791b69ec725444c08f6307ca25d44be9213870e16c4318879d0da23d843bc87850826082457c51e98e561f0c80a510f85de3eea2f4c09f0bd1428e3188ff290ef16bc43b5033813e026a80ac5530b8a168a7fdc5b30b622af27f9c3871f27153c33786d10f0a063a7c8c0bf04c93d560b89002994f47a433f4b078b1a2832572c66d15c306f41c391d4912f2c445f881bd214522561778271061a0b9a448c8910b6e16d45724891960e16e465348778b6616c4570482b8c3613d22f4c6b9013709948a640198cf20f9417885e90cfa4024909809b0d6636cc6c78ff3168243c417b86130c1a13d435382e10b863fec00c84171056224444a889710ee153c31f8f1fa02a168a415c5031062210c428882b200605c410f409ba4260fbc2f4867905e2402433e807d1eaa3c7c0a6910f013627d44f989f1107a18ec6bc8f9113d9026e33e85030cf20bc4804807d0136210c5038a09141635e431d8a031f2308c42a781b123553d5690983ef07e2405c178807d03f23e4c7aa883d24553d56909807d05e2405c1f881f91f260fbc33c8f912066184c3068f5509e93e462f48503242601f4178901707e207e47c983ef2536116c35e900309ca13d40a68f91030e1344426529b908648ae7c89148a42717a4178867924261acc7f98b4121e2184c27a82e1245649ee92b89d90a0a27aa92bc5070a062772909c67905e217a480483e524ae484c94d89f113e626dc33e82f113b227d428289eb22b6185417289ed05ee153c93d8302a53719e417890090cfa141c28189dd13c6279c4f289b522b618ec30a82e513be0bdc2a7865d24f7) (q (ReplayFast.packedGroup 6 0x3e7a65ac019196a41de27f8a00996b022478890771a26428c65a50779e2247fa834c1ef07413c462d885af1955333683b9014962717143208698900b16bc33791b08f5f33b427f8ccc8f3709a4850479988da153c31d866f0c6240fc28687970f321e6c3d787c3100a099c7849271245921560dc91aa89a72dc481e8b7a80ff01fc00c83e516263c4442a84ff0cde18c42698ccd0b5e1fb43c9903f1411134e27f903d2456134c57f4855a0d219f42818ce515ea215466f506993fe48ac2698af69e23328c788910f0cde18c484b90691701425e81e897a9e23328c887866f0c623dec5bb4b1387ca31ec318909714251b4e0de86d28eef0f943bb8d1316263c4c65a4af989fe140c4fb407f80322be403f8f11003247ec04484ff13ed47ee28180889e230f948d48f1123f633fc98e8ca0a3f7476c337863123f641a4913d31d193147ee3188ced265e32a2788d1a91e2247ec8a74f118c763c44913922b8b5e453a913cc95236716c48a7407f95f2006403f8089194713fc2818b6e80ff0bc41f291a919462e245ae807f16ed46a627f85070a06324a651c2f119462dec5aa8b6f00ff11b403f4ca38c76328c2a78f1122e346a45a94ca38c763c445b84af98032261457c808918f713fc2818ce695f319bc31883e518f6344c67d8cb523b613fc368878522e22be263dcc7b23f634049548ca298f7140c8d98c7b236f038c6f951b38a0618c484bcc411f8b091c8854c7b8a0619bc6778cab125a11b42d893190702130463d47778cde29cc8db407f8b5e0e1c245878d0f721ddc3e18af908263c240d8807f03de08da44bc02703f51cce67c8d111622225c33887329ecf1e4c81f4f638bd2334c734c45b07ed334e2f483f719a6400a577c2ef0d7e01f422d8aef204e400c0548fbd0c2a0d0c90582e502a6336601181fa99a717a41fd8a431f892c0e57e903f16053336337863119fe2c246768bd38b6641a25b4c27123ce3d9c0a9409b8d16026a2d3cc410cde18c48ed8ca91f1a315c67685a708da46cc34b919695df0fec0098fc526fa0242521c01327110e860a98e6905d1006600c85ad0d121a342df85bd0742290c79b8db324562bbc4ae897713da27bc4c789f3037a153c9684aef95de2da46668cd317a633640de864525e9290e1d089f1148600641d089f51ec627cc1f289ed0b7e25740de85ad212d3d8e4f6854f0b7e25740de85bd13b23c8e31d8144998b1f1c3c2925e948725dc1d0c0190b7a1a3434485ad14863cdc91583a1141e278c50d8cc514290e8600c85bd14861a24346922b07423c8c2de83e51ec6284478989e49ec71a246d98f370b7a16b41f28f630a9e06f478989e125a226327b1c6891b663cdc2de85ad25ad3c8e2df8969244e3cdc2df85ad1e460e1c0ba896487431a2434685bd24563cdc2df85ad07ca3d8c337897d074225d27b1cf6315954a062de93e50b7e1a44344807d0d5a3c5c21c8f1b015548ae33c86471f363fbc35383f526f60dcc27a82df0c55290e00c85bd0b7e16b45218a1d141e26044b389e3037a141c9614a4387ca19bc9408a430a0e484c9154493a69a124a915c0190b7a284c52185070cde18c42d683e50e561f0c80a8a0d245616345084f938dee09f2521d281148600642de83e51f264b1c2de89df037a279c31d85bd13be153c2d691aa9f2716f44ef85ad13c23e4c3e387851cee2502963c58d13c94a0600c85bf25024b1c4b583e5263b141c31885c922154b1e7918018a5030064913c5bf12c544ce1389261061a193415888090549432e0dd8a389e4716f42df895a960f00440ed4a43948619bc00c83e512fa0e845834f138a0e19bc9094b078b7a25d2278c6570cf201f444a926109e23c8c98191610051290e00c85bf12a11f2e32682b105490e86283921280330e843598a430f9636cc79b80191e262bbc6668cd317a606f494d8b070e693c4e359921b0b863cdc33c91331b1f0f946c789ed0b66153c0de85a32442418a6c7caeb15e22bb42d7854f245e2f5678985a297a32f545688bcf17a216cc2a78abf837a489a521c7cb0742486c2e18f3700320f9455f8b6916ce16cc2a985a30f8e1e145b28f3716ce39dc52142d785ae1a4a42cc50313250b5e3288d9505ae1aaa3e5c85907421acc6d98f3700321f2c4c08967141e28544cb85b7037a153497b47cba436170c3598d8f1b660f94940866f0c623cdc24385af0a9e168c3e387850f96255c4df8989037a1914134910b1e7e12143d747cb8b5e153c2d187cb0eaa1f1c3c2930b0c623cdc359910b0a064c744b092c708b6400c7cd817121954c760de9062a58f25944b489530c8a1972243c66f0c62258c50689950b66154c32282690b461f1c3e192070f5e1cac243827ea5033cdc1f2897d12a225fc887854f0b461f1c3c28e77126d489e31e91aaa4371acc33c8f070d4e186c306910309e944ce7cd900905ae3652887c5af0b662b12846c5b30cde18c43ba86d10fba1e1458e8b89171e39dc52743a1874200641f28977211a27d44ae89f113da16cc0de90978a9e16342b0913313dd42361d089f100320e844bb908d12b916a691481cb0b5209fa846c5b313ea27b44f98855837a215259ac2f7244d21a622d90030d7a21a498e8b34a0971d542d185c3212e17ca583c7b91cee2a42572caeb22de2bb2269c6330cda2b92267c17303a9) (ReplayFast.packedGroup 6 0x2bf483a8ada97a329a4642807f0032201457e86b31b663cdc5e888050b7a335464d9003148610e4741914d1e0e18e412882f7191637c466781bd15e133563598db307ca335465e8ccf198e16bc27e92d299ab1acc6d98f3717a2201431f8c8b0b86363a65dce6913d1322e2de86b31e0e2c0c17b86d5a29a094436a865c990b01fc4db807f13e629a466a854f0b5e00646428c9b0d7a01fc1f28c8b0b7a400c0b88cbb0c7619743ee87e70396412a664c5c304a217ca65dc07f13e932460dd8e38991716bc64d86bd23d60f941fb83f90872009c1b98375192218ec4228c8b200605c432e87dd0fce072c3aa8f09066a0cc40f7825105ee4534346869122c23c7a645ccbb191614048a74c918b5e18cc3378cbf192214043688cc9261648bc66b4cd580fe27b2642c07f14d2006466a8c849e2747f41814eaf84e20bb266ac9e907ca3354734c4fd13d538ae03e80a907da00a4193827905c933562a785af0c663f146ce4cc38b5e4af48d74cb7997e211465d4c85803201fc5348c850b7a19bc65c8cd1199e330427e924b0b6602245754c8587ca321265ac6550f5d321665a85af190a32f466e8cc70a1a13f42438cc919a932162d78cc3190a32dc664c6330b5e19bc39587b90b1e44dc8d781bb14e932de28084fd190d32166428cb71cd232fa661c5af0c6638ac6648cd71916330c734c505229d33262d7866f0c7a19743ee81cb0eea405427e8cc89c57321465b8cbf197614148b74cb5997233446678cc1191213f48d94a6980fe25da422c5af19991a761c191a4890f40543e28b1280ff01fc359801923d629a4243807f15c21acc00c88450b7a2bf434e8c9b200605c45218e83229a18e412889c1201e286a34ec01900fe121c4228f370d6636cc57e8cb518f60f94328869d0d55328e2db877498f72dd45c38ac917222e3458f86710b6e3fca5a0c1bd0289121e03f848715c31acc00c8311112e1ab457e8b40890f00642438c9b00fe31ec2de8afd20062b84521485b90b61eea63dc07f00320fdc21c8d2d090d2d0621c83f6890f01fc359801923d6121c534cf9b1fde0c745a583fa944f06f40dd8a26890f29a400c807f108a2bf444b8ae10d6636cc79b863107ca2c0c2e18af92216121a581c3fb06ce16f435980a700fa3c1c18e80ab08be38ac2f94afd8b7a1acc00c80a70cf201f417890f11d5e2d0430690b521f5225e35982ef06221ab478b8439112e0fea534c01900fe21146518a690d6636cc79b908d12a12b862de86b3206529a62de8088908b01fc00c8805a0520fda3ccd1d3235d134e27f850716a501fe00c91eb00fe1a442df85bd07ee0fe401381fb085a134c8018373004a02a43cc92610306054c087914a8f3300941d04787837a47523bbc5931089134e00c807f09a616f41fc83f723d63d9a269c01900fe16f48d485bf0b5a0f942698a690cda39a43bb8c7b1602327c5708cfc8eef46a45c38787070e2d6a269c3e5003201fc2d686910b7e16f43bb84d30cde46a431887991ef62bf44028b03207e484c6504afd99323c4c57e4f7ba352484278fc2e517a718743d7c1db0b151e663d791a9229d134e33791a909a61e645ae921315951e662a7866f23522f4c8b8879924262d525e9cac30f322b02269c4d3171101fe00c8f7b19362f4c03f91eb1e3e334c577913307ee0fe44c08967141e278c21c802700260d9c0de838703b607242c6911f224643dc2b58a149ef7006403f83e51e3e28743368cb50c62281c4fe8967141e40fc2db91b09ecf02a45a5c4c3208d21165c38b7f16b62e344228b4a98df33ac6718c9719e221146374bd380fe2f4c00c8a1d1e3e27f427f866d13023d9c577889112ce283c57089e29ecf1af464d90032066290a78fc01900fe28744fe84ff130202243368a0f13c6252c2da838703764752734c66d196a18c457d8ceb19ee16dc7bd4a69912232d467c8d11196619c42368a6898f718c481e907c97a7006403f83e517a631ea65ac4ff0a06338a63dc07f14392f4e7c58a0694d30e1c98c4957870a122a03fc07f0c6a00644ab8a691936409c6694a6987ca29a42d78bd318f6153c2d786310dee4d8c2b085030f663d9c78f4c7b8c6231ec6244bd392f626144bc9061275929a633786311406284c4fc89630a062f4a4abc07f0b4f1ae431a90f080ff006403f8c9b0b4e255c5344c9b885a39a24abc6bd1936400c521914d196a255c27f89ff04a205c418187e70eaa0cd457789b892af18c44ab8f9f92d24ec4508495784a205c431883030fce1d5419a8aef12ae4ec44de4f1f92be4ec44fc4cb5a0ee32d264dc3e514e6326c78f89e512d23c4c5084f1f90ee470a64dccb509fe141c64d4cb58c62312650993b112d529a62d38019212e260c4c2910f2421290e1fd8a431df5169e03f86bd00320f9465a8f9f0b4e116c801817114d2170c044867d09fe27e44ff854f0c763c7a534c01910de17cc12880890cfa13fc5348ced18922a7c2a781bb066a15843a8c7850ea129a618187dd0fce1ed43aa8335188a29a464ac54f03761582541c0530739169e35e83e507ee0fe4054842d0872453401282510b4e19f427f850721462a0c81b8c948b4f21bc17890a120d2169a851d22719d942868b9914e9f3f00647cf909789fe25e27cfc01901120bc41f283f707f202a42168439004a21bc91283a103de)))) (q (q (ReplayFast.packedGroup 6 0x25a40de854f15e6168c57887c695e716f42e1921b143e171450b8a0912d206f44e184730c6e19e4577874f096e062c461865502e60cc434b90c1100320046c5401b803621a2578d2070f0a2bc2572c20b05ae260c423c6331f3d21060b988c2906b16f42a786bd08b6210480142d78416211c16b867d003211cc27a9017029a2b941f2883520e62b6e2a781cb1e12091c2d14835906a1974917863b141a3cdc509483588e613d441a867d0fba1bdc0e592290b7a405c23986370cf201f41f28283253609f406f89950c0e099c24c85a3072a170c90d8a13202a2b6c5064aef88e62bca551c1b715452b96239801b110e153c33e8aef0a0a25840de8ae502892bbe4ad81bd15dd2bce3da922915e33cfc2d3828295df46ac572c5fd21010b5e00c847309ea053480b8ae50c6e16f416b898512fa153c33e9379060521062638187017602bc2f9842b0b860de44204ae5803628aa423c20b108e2bb4316866f0da2481c9858ae514e12bb62d785b312c50b5e33c86b305ad2b96917914f233206f494f8f3712d529c68a791572332284c31e8f37253d211e316820b0cde0f94887897d0da24c2c423897f1e6e4dda423c66f0c5a1fb43a590151fe626144b686b31b65132e2de83910996116424c80490855006e2d583f5004e006c00984c71e4916ae04f842d1e42400a2d3c37901be1262105c01908e613d40a6807d0b7e0bc410583f107de16ac2d3867d13062844428854f1f7235e411a8231083606c424c80df10634cf414145a78b56082c1f785bf003211cc27a814d0cca260c31982f100fa28444288d790b4d16ae105801908e613d480b85ab0cfa0fbc1f885bf0c6e0bc40a684730cf201f441a8fb91af244ac41882310a9e211a41ac00b01da132c41a48478362068c31c91aa8b57082c2df80190cca16aa2d3c5bf0b4d16ae2df86370c5a0fbc87886b308e613d40a6866f0b5618ec7d988318b7e0bc403e884721f5201689889948b5718b43378a130b5e3dd22d3c231036244da105c5bf003218dc87886b322b611cc80b866f07ca169c319880523b621a42d58c6118ae153c6ce86d1221607bc90387850b8a47d462d8f3f10620de45d9849904d2082a434c9e50a0a28222d5d1db0c6619bc1f286d10e7e16ac50f8999142209a48fc82431881211625b892a8b5718dc337863323b61fb43a584730cf20f9413885ab03de20c450f9015142d20c613882f108e618dc33c865722c218ac1fa8557013e21a48eb45ab8cde18cc3f6874b1f1a3d842d58d9d1a16152c94548058b4e006431b85bf22b620144228831003219bc2df863721e221148c086b3249618cc3378c59176a1b44134920714e209f2422c5bf003218dc87886b322b6211433e8ad10c76221c2a787df128e14144c68a698602467c85e87db0a5e468c3e44887940614144ef4845a14216fc00c863721e21acc3378f110c664ac44cd48058c6e16fc8ad8a69100a20c64dd85051369201680b85bf14d20f94178863721e21acc4e2880504e211cc33c807d106221144df865722c218ac1fa8557013e00a478e8801212208da402d18104e218cc31b82f108e619bc33c807d07ca221c3f6874b202a314c32b91610c560fd42a58557013e36740148f1d03de2012534c5bf0c6e43c4359915b14d218ec850867d15ca280c2a78aeb8fbe251a572c67d0c7614144ef8ae18a9e1f7c4a04adb8cae2062534ca6915a3282c28289e694d33c44138863305e219bc1f286d10eea481c3a78a13188207bc17282f7065e0944118823503623c74141809f01be3cba2d3c0190c6e16fc8ad8a2b1e1a169a515c97b0a0a25d2434cf1d100b200411b45a7a44a00642d3897c900311cc3cbc053009e12622d3c54f0cde1b443c2897510e212cc4b9407f8a1a1e5c40084e7245a05048ce401980fe00644f840898c66329a00cc8050112006417786790b7a3eea00cca690b4e2014044807f003216342de86b91ec632ec2f483fb06e60dd4115863307ca21a42e18a2b1f360bdc319866f221630f45758a8f0b6609648cb4a2ba216334461e8ccb179e2bac180924290d316f42f48b030b7a18cc33783e513ea21a422d8cbb15ca16cc3f6874b202a27ba434c9f50c660f946698cbb15ca16cc43445a7900a16f42d3808890d318cc337886923d218cc66593b115d91f162e290150f8a4b82434c63319a24ec4579480580320fdc04480a907f247ac5a5430f8b6216bc644422b8c6a19e4138864d0c550226402807f00322b442de80890c6608ac577830f197a333c5788cc709fa4ec2187c0190b7a08ac577807f197618cc337830f15fa18fc32e87dd0f6a21a42d9877490d32bac51585af19290c3e930889503f6008c01390c8845716f4187822a81132b442de880515c201fc00c8b611dca2dac5b68b6501122bbc5b184fd2259022600c807f16c216f435f832b00fa097c8a6808910d213f45b14ad1900a2b8403f801923d60fdc1fc842d0872009c012837510de07ec4bb8ad1197a333c647850110de2bc431993b095a310b421c886f10ee0f94930897701520bbc337815323ce18743d78ad10c7e2b6c8ab850113b12b463198bcf17862f34568850127612ea6207900495fb18cc5e793b115a12b6e65b8cb890df16fc437480580fe29a46428bd1188601fc3598db317523cdc61f85530c7e006461e85af100a) (q (ReplayFast.packedGroup 6 0x3262362c01b09e20fdc21c842d0f8a21bc05483f9004a054c1b98013004e1b1400c4835a40e4d123e2c01b09e2060c1fc802507ee02a40a987e923b6009c0fd8375087247ac03e83e501360bbc930920b17a60bdc3e286330cde1dd441a87ff143e285c2868b1289e3060c4c1801b0306006427885bd0c6e1acc87887e9108d246e0de80888f8b33cc3e28cfa8f27195c2ab862a89e300642de8183003619bc1f287e909e216bc56d82f112362b842d5849901be2da43f486330da21fb4903879316822df450f850d1076139c2fd814115e21b6a56dc7e90b5218cc2de83e5221631042e181ef15b611d423b83fb013e02a422783a10d1609942f94adb87ca1fa4319910b0b8619bc2d786d10f0a153c56d91590b5216f403e849915fa10ac024925b01223d2405883270be61a2c9054afd885a2bf41fd4b7da0ce2f8a5a0d06717b92b6e1f287e9188207bc319910b0b8616bc33786d10f0a2b6c1bc8f3f15d706f40dd8a3695b709c42de867909322da43458bcf08563acc2f945ab8b5216aa3f4ca0909fa27fa278ca110307006c57583f72052060a105cb550a022dba0c1c01b15d60fe41b98013004a009c1fb842d09e2029c00c820b03060fdc1fc8027087210b443781fb24c248941778375004a02a48f5807d07ca29c40a9920b17a60bdc5a08adb0f8a2df45b9850d0fd12b6e56d8acc96832e2c3e28b848417006c57583f70032082c278801b15d630f45e1854f0b5e0bc41fc802507ee02a431683e514e22d025e1c01b09e22bac1fb83f9004a30f45e182f101520e8491281ef07ca43b261ec01b01362bae278862d003619bc00c86370b7a16a41408aeb0d663cdc6d990f114e2443c3ba87dd16392bae00c85a9003630f4011802707f602a457582f103f20e8261ec01900fa006c05385bd15d6436c8cd82f10b5213c41408a71123616ac24c8b691c560fec01284b71e492da61388b69019e479a5e9cbd317a307ec8f34bcf885a0fec1ba8f4497872dc427e8b7a95fb009400990d295d700642d484f100360a04337910f14e22b963168f7494e325ec27e897889e3006c053801909e216a41fb83f9085a10e4013802500260dcc4378183112e29c20c1d00303063c9255fc62d20e129c62d483f7085a10e443783f9004e07ec1ba802501520bbc8f5807d07ca054c905889523ce0bdc30e87af14e216a4216843910de21dc316866f157e4ec47df4abf8c5a1b4498583030cba18f46864a7190ee221c5728ad08b5318dc2de902689e3006c27883f72052006c27883f70032082c00d84f10b51290e22185348b530fe41b38373004a0fdc054862d0cde00641f2809b05e20e840f785a922e643aa2d4cad10c7616a2278c01b003218dc2de828114e216bc2a784f10d663cdc8788afd148613f44af8abf13f5290e4b08abf140913c6538801b09e11f7e0de8a2c89e316bc00c82810b7a19bc27887df123616ac5218ae18c5211dc570914705d513c600c82810fbe19bc2d7862d0da24c2c18184f08fbf153c2d78bc30c761f7c5758bcd89fa25125e1ca0b09fa2802538c01900360a042de862d0cde18dc53886b31e6e43c457689f91406283427e92b8850316f431b828094e326f400d8a70976b16cc57b4a7187ca280c53882f1142627e428683030fb64c2c8d1807f1e7a09c44ca4a71969618b43378aed0da2481c9858a7096bf26e427e89ba9697280c27e89f88b5319f424c80df0cba16a43ee4b41874207bc6ce4b038c5a197a140c6bd21e20a0257ec6b30b7a18b41f2910b0b8640cc5814af185ee0ba2570c62908ea11dc86482ec948718b436892070932037c8c291568d3b458465a409b87f2009c1fb81fb004a02a404f83a10d22026a2d5c2f10b7a0d9c20d83fb046e02a472083a085a70fec35582d3270d169e1388f44850316f464d90031486082e05485aa8037082c4c1820b003211cc00d8637204e16f42df85ad0cde0f943198969142206f42a784b110d21b44620828103de09a493089988503481c3c282810b4e1592105c01908e613d40a6801b0c6e409c578862d04161a744be912d13092b6e31691370372294234ec01b0416006431b90270b5a1a7431d8a198c5a3d6a34ec47309ea053431b902715e216fc278c62d1891082e00c847309ea053431b902715e216f4105897d1456153c26284f112e61a744c244f1803211cc27a814d0c6e409c2de820b12fa153c57885bf0b5a2d7c55e863b0cba1f743da856103722902105c01908e613d40a68637204e2bc42de93e50b7e16b480b83e515c2131410584f1143218ec57e8adb22bd2bf64ca82690cba1f749148f9295e70d9c577c0510735286650989e712d6266c2a781bd0c7e0512105c5ad07ca082c50c8aef0a9e2bcc0de929f12b24054910887095e7153c7914aef999a283250cca13143225ac2a7863d16812b8600c847309ea053431b902715e216f42df85ad110e2b4431d8ae10a0a25840de8aee95cb2bcc282896115ca2812579c9e112b62b960de8ae4841716b49b4820b15e62bf4652907515c52bf62d683e519992bce1059369195641d45744af186224a02577caef22bd2b966629014906b19bc6508d03257634223e3c42b0092434a16bc6790d66440c355420b8c7618f4657401b803211cc27a814d202e082c16b898315ca19f4508801b07ca11cc27a814d106a) (ReplayFast.packedGroup 6 0x9e45e8478ba1962b32246c0e30da2225c3c5848c992b0de42b24c8b8b7a4022642c54f0b49316e0dd8c5a98f719e497e8bd08f3319bc3cc47298e521ef2464c1b9119131be1c2881e98b74a6c879935a98ab06f4624c85d26b5311e338866f19d5310e395854f266d1dbe90f926304fd15be0e9856e88231dbc2084c4187ce1042448c0b500e921de43b8890987f18bc89b449381c6124a61ec0a908d130de2e182f71e652fc61f2923c97df18b47bf4be9886e0fda5f1c42d07ed2f861f2837908412f76338866f192d2f4e071934d26a9133e22184ce979f0a4c1724bc3864e0b9a5d4c5050a062d423bbc3110eed2e3e336866f1a2d1a7e3ba87ff0d3d2e1e21b83f49703038c9aa4b7f855e469a5bec50b0d552dd6328873296d318fc8b1881e96033fec5808ac888c711b423147f582121fd25adc30d0cc920e62fd93188b5719bc2d5465f90721ce413e86030bfa197a5a0c60304f92c7e12c832e962709dc1724b018b722d6a57ec50509fa2d4a570c2e705d201ec13b4abf80f201ec174427784ee09e4014477785d201ec3bb48978c664742445d1eb07ee42dc25747b78f6e1cca41dc6710cde33da41cc7e721611e1e86c84288eef0c4490547338d6e0c4435546d586ce0fd2369c63b26451b1636285b10b662b9a362cb0f0b7232c2332c6591da911ae23586090cc91abe0db827c8d3b20241744665a14a12622f4c1b1255516ae336867119f1169e138831b05cd132e138831b05c913260db929a85af18fc8ab42d38a0a278a140c36707f1029e35892ee81372afc2fb8603264502561818089a3561f7430393f4803717f442e401980320b5c053828105ae006c1f282d301122dd45bf84fd0136006c169808916b62e1c2da82d707ee10e4216809510de2dfc5ba84fd0ce20fe41ba801909922e4c79b86af171a3fcc58f44c98c5a2cf431d850d0d2a13f433c86db0b4e420a04ac01b01122dfc16b8b7509fa0b4c1f2809501372e442c68776812b022400d82d705a60fe401383f716fe0dd421c91eb0032196c5ba84fd108e32d463d408985ae0b4c00d80190112132426584b50c660fe41ba8d0f19ee32c42da86710da2481c4238bef10724a6a044c2d705a60fdc044801b012a40a400d82d70996026c67c8ceb192e13c6336863b09cf16d4581409b80360b5c26583f906ea0dcc00c86370cf219c404d8cb31a2216d458186390c7e18ac1388bf081370b5c1fb8439085a006c1f284cb10de0bc404d84e7186e16d462a44e78a1a0c0c3fd87dd26160c043da92290f2a01fc41d826704e2181413e8be9178e15740c7409b8c7613c204acce319fa327c33885b50a022c0c31c863b1d06341a044c2d705a60fe4009802707ee10b404f801b003202540e4809b0112225c26484b50b55132625a8d048113224431983f906ea0dcc1fb8089099613243598fef1b6633dc5878d0f17de19c40de8ca689930fdc1fc837306ea02242658891013e004c04a863306ce10b4054807d07ca16ac2f4858d04561a4419384992416037c26481410e6631bc273866d236116ae265889119ee2c3c6878cb11a2e19c40de87870a1a2ea489340899122338c6828b0119fa327c338822b037a14040448be081370b4c00d82d707f2224401383f703f60dd40128439015247ac04d82ef112e49842d584cb02a62f4c3328cf915f633ac64b8cf10c7606f42a681448ccb18cc33887750fba18cc7bf922f1a2916ae448863319c62c0467e8c9f17c219c40de8501194d026e169801b05ae0fe4448802707ee07ec01284390152054c503888b01361acc7418f070c3a18e417b91e70d221b5462384f18ce22c0a265c50509fa325a169c01b1302006416b85bd0c6e19e426586b30d261acc33c86511d060b4a265c01b00320b5c2788a1b00320b5c26585bd21b61a7400d84f107ca1b4c44586650b5628742d482f10932037c31d86c520822b6e0dd894a8da7006c50344cb8c66006c00c82d709e22b6c68b8cf91a0e34442658b110ce213f43694adb9436281c57e888b89fa27f2362c63b19d63154362850d04e219745f48f810fb51b1631d8ceb1e1601fa34ec0a700fa2b840fc919a85af0064258869d05ad132e58885b71a210b5e00d89810032006c16b863709961acc36287c78b7e43c2362ca1b1e6e283c4b389e3142a06f42a6863d0289132e00d82d71436281c50e8a0f13c619b431d85b50a0a455a16bc01908e613d431b85bd0996194416b44cb803600642d4847309ea132c44583ef07e2405c33c807d140e1f1c1ca841b005209dc56d898106f211cc31b8a1d0d8a1e4c5898a1a923716dc48d4b1395fa270453489968d8b19b43628afd1a1e2c3c2db878695fb453c578ca0f0b6e259a56dc5bd029a0bc46bc8fb904691f1e00c901708e62b6c2de87c709312b6e00d801908e613d4265888b07de053403e8e32908f19e42d346c58cfa285450789671436153432090748d3b12d400c44f1814e18dc2de84f107f6009c012801306e6133479244f18d72409c87885e88037006425a801a830706f40dd8a2e8037006400d80a703060a06263828107f2009c012801306e63c92140c5a90501060e00d84f107ee40a400d84f107f20dd41b9802707ee10e40c191eb003218dc1f286c516ee2d745c08b950b621434243869d171d1f163e2850109fa32823e2cce50a0a))) (q (ReplayFast.packedGroup 6 0x6a5bdce4f0bde38d257fca130376253a561c41b1dfd291e5238b7b03722b0a551c0531bea0e720c1c18315462bfa913c1bb128d48960dd894c8c0f181c13e414382860d128e3c5b7238d488e125823d1d75486e04682388eb349fc3ac521988360e7a909c41d1dfd48461a284011de948362a69338994318d431b8a1b142227fc4f98ca113c91e662d78798a3ff149c74151fb93e6038c4c151f58cae0ab28f4c4af09664e628ebc1bb014915be322856e8f6f05840ad87b689d70be48ca832f03de491a1b9c37309d60fea8e8c4f9103a13ca147c5c3051d471e0de801aa2bf471c8af42998c56162c91982989b9300446e442998532076a8e1c1bb0035470621f92ce9fe7194429486aa8ccf059c7f9428d83a60a321a0c667068105e62988178812b18ec2db8094a36718dc8d8c6770d253d362868f4ca35f18cc4c14ab995ae2ae40dd8a24994313fc236854f070e063c1f38ca0a3530c1c13782ca91b718c431988da81a7033c06984f4a34f116c210509180f642428d2c6b720ee1aaa8cecaad149e06f451b4b89836e06e45c4488d911a2c6c0db8ad2911b06ec0dc8ab68b431684446519b8062019a8ccc0cb028d461698181fea303069439651718aee18aa8b7c02d00cd458e1f284f2a2b7003c8ad42cd84de0b328b0c16702a1456e012839a9b9b009c0128dcc8ebf1d7c3785159940a22fc0b989bea29f06940ed514b808603c28a3c9c5141605cc462513786ce2e1a1abc5bf06ad022628b84f4803702242fc801a8113022432e479b8c661e6a0e4c053039144ce31793170bf217dc89a46998c7a171434c512d8b8621ba895c2ef05d20d540ad90909df7153c3dc87c31df61582678c2f304be33c27ccc0531efd310e3178c429c1f16fc8134cb18c8648343e445e19a1e16d465845d99c1e00647ca85d90c2613d22ecc5e10bb23e649335127a466077a1a2c36307490cee1a2833b0d253ba6774917aa1db43b43a75123862a0af2887c5bf23c92df617b8b7ca207140c6f950fb85f243aa876cd9f21d709ac166428d84de0a3286dc1410fa12f6e5ed922ea1b3189c30c82a8a1a719cc135860aa19748a4339826b08d6182a7d2cf7d0ad63e9277dcc85036207bc1184c9b87ee16f464d8efa9f6b00d47da4cbb82264c922d1c5af0b4532162d78c8495f32be465d50c98b5e46ba439c16d10e5306e3368c1aa01f19b48074f0d8c663c323a0c66f0e8143061dd803300cd3b7608b93a9077247746f2800700023b7285bc0452445328e3178ca2a16b14d4927921c84bb097405550b18d6a146c2a450a58a021b42838c6b520e1428e021806ea143178c35650978a3e1522848c0bd25c942362e880aaa0fb14747415077862e02aa83ac18506a941c628b8548a0d314343e45061a4c20c3410a8354a097011c928504780ee01f4214503f80f201f427c503d82160aa257ec6292379082e57e820a91cf0bf4473503783ba0a8a7b1cf6318c140ce73485f2a053080411b4b618a264522269c4d316c214045a84da5a79e3d7c9e98f2a8b4b07cc79193730b4912b64718da50959405e1358feea01f19cc3378c2c983719c43398c1aa00b17f490e4ffb80f201ec8f34f7f80fa3dfa7f9c16d05cd3ee633b8fb89fdf0bf41664fc5813209927dfc2a50fea0b027ddd23106053ee67888fb388f24d827cfc10509ed3e6e0f982ca987b027461e4f9384b207b27c6c09f04c936969348da5040e21ea6fec0391bf93e2e44a82bc9f13058c06a810e9f03059491c4f7f86ce00a27bdd2ad0ba93dd612f82389ecf097c100823097232e4456544dd9b3e1f5426e82cc9dcb18cc7724f658c8646e27b1cc2f05f22fca7b0c2fd06613d6e9b38f5e9eab2e1c27c4bc3a29a0fda553c659178529f653e8aa708862a2a6c7c6571e2218aa5d9cd8f17653cfe0178066899f14142674df19be23dbc9dc90f49e6706dc0f54f23836e347a790c09d06492e4659681f317213c7e24d84a303453c461398f1080b3016c02c44ab89563c7624f862a9cd3027c2ea4db98c5a36e26f8ce691be13c4613a80289e1710c42344f07858221f2759c17317fb141429c4bb397fa0c1c5d94539888614e2614cc2b0b8a30a2734c1e903c63df2719c26b210138ae8e084d491f30be447c4df1a25e4ee47cb4dcd84f60da26cec05101e1363e18082fd1749362e06880d30c55354e15982a490bf09ac1348b9e814b217c181405980b2029419282a29a2b11fc1fa4831837a20c21f6c4271df60fb48e74d0d870a1e6204ac1bd0129342e61883831871342604e83268b47153c2d14d0786361092682c31b1d45336e336866f19b533de1c38cf69a07146c79b4cfd86223a8a394c729042533ee2858f5499ef0e146324cf38706083a22ec51d0d59113622e844d015533c635f835499cb18b416b8f7f17d9222e5f4888a8037006c2b04ce38caa18ac40ac5551029215631f885499af0e3c24c4cd580a637323c2c5b70f0932d63c1871a90ab153c2d78854992b32d42b047858c5e06f43688785240e0a0c13e80df0c0e325424c4cd38b7a10aa666c7270e9d332e2db85af161d331e9908444998b140c3178f74997b1acc3554cb98eae1ba265bc6b30d5132d63dc8f64995f1acc9c54ca79f1232123cdc63f0f35329635992189943354c3d9478b837a1e2a3efc1bb0fbd327e3c287aa9933) (q (ReplayFast.packedGroup 6 0xc408180c511de1bec8ee86c70dc60d6c03383b30b2a17bc0ec8581005201345bd82451dc12dee86083b91dd520de30a860d04be18d43a282b9058204b4156813504b60a140888121043208940188dcb1b4e382c47791dd0dc6019c1d985950bde160474b83b91d19096e12f863504b61d1609082191d0a177c1238ed282430894018825f0e8a20dc03386dd24ea2dec6c08e8b0c6a0ae409082851ace04ec0968d7111de35aa090c63505720a14745812101fe35aa5bdc7451bc620de3a285bf0d1e0894018863504be080c08882c11d160204376929d256e01a40f28e63268a16042b483a91d891d162df868f044a06c411b81030c6a18dc12f83b30bde177c2ca87451b1a3c3c1258e7500b616040d2914f1dfa0a141db8eef072e0ff42138f7f00a236dc76582c1052e04ec6ee8ee91c451d1631a83b30b2a177c2df868f044a06c411b81030c6e097c10183bb07721d1441b8b7b02220b047258ec51b3a4dcc25481151ba12dee31a85950c6e0c145bd8581229e3bac7628285072e0b0414b813502760ff46ec8db51dd238725bdc6351cc60b0415c8135025a04ec1428da31b8e3bc4703483787720eec1d9863704061b7436f81910dd62ffc1fe844308020e5c7768eeb2376128426b850f1de51d166c98d870b02092c6bb42258b7e08945bd8ff908821d141dd85df1a851d167fc822516f608547a8825f0e8a3a2c0888d892456361441b90c0a45708945bd82151ea23fe43a2825f1d163624088863700a6071c0ce8d770bbe364c6b084471b0e1dfc2b5929d256e4e9c6014d898c6e0ff46c4921980a60e7a6c4c3fd022236141ff90c11b121b7493f91511c6e361a3a2cff9044a2dec10a8f5104be080c90c919b081e392c08887449c9718d472552198c6e014c1cf83fd23374d345ff4ff996f608542f785df1d2e091c7874e8b8c6a0b046c04e4b85823b0a5bdc2251aea2dec12f87090222378e10187448e1318d43844b7b8c6a09441d985950bbe378c5bd42258bbe08920fec04d0c6e07f2112c225043238c41238e569bc7395c1dc8e450b02092c7164d438766085498e8e8b048e3bda41bc6e70f06111a38ec05101e507f61b3921882b30124079412f87fe111a083c68f04c216fc6bc8de900ee4cd2081c63504be040c08381350581041e081863701de040c0668dd126c2390471c8107025e384c08b80c3004a003c31b81fd1d964de41ce8ec302b2350a097c12f0c6e03ba083c1030c6e041c1e1c11101dd041e0548103019a37449b08017003a008c08392db1c260f0c38e8ec2878700940078637106e0e741e184591d8a3b74765471da6c2040c0668dd101861c746a1d0c10bde3b2a083c60d0c2a0a9c75f81db0492398a081c1070c6a097c08182c11c8238e49b9863726e222ac38fc1bb114d041e9b0825f0c6a040c160937304c2045408c8dd11a86384a081c5ef0046041c30a8613020603740b2860d04be18d49b0805f02b604fc15c82ad03ba059c34386370a9216047158023020e1854309810301ba0594306825f0c6a4d8402f815b027e0ae4156858f03b9041e08380c31c824d8400b801d1af207f40888025001e378c7278da11b8600bc72583b30e3d392e30686370c260e7472183bb21821b9c3c1844707fe392c21b8435095d378e0619361002e00746bc8111004a003c011863726ee4de41ce86350bbe16546f18ff90dba466c18290c1077239ac2c08eea9ff318d42ca9275075e18443068ff90f5d378e2b48de3245616041258dc6a6f34d8401880c3004a003c011863707660f2c03386dd0dce49d43c1844707fa0e7c2ef858f03ba03f46f18dd91b8e15ac9155377818607f40888ddd0e3a4d84012800f0c6a18dc8cd8305076639d41ce85950b023bbc1db8efc83fb005c00e860d0c260f240fe8107095d4dce31a82c11b514d860078261045a4d829b4c4c100e14d869b085ef1ab94d8600780250c6a18dc9b083b3073a16542ef8d511ac60ed46aa858126c7092c69e536184be09849b19360a6cf18d415c8d48a6c7003c9ad81351a914d86130800f004a18dc2ef93610efa111c1fe839f1aa2103c0498d22a6c3358c69382030dd608cc6918219048e35029adc70b266d4d369908446a68b4c249268236a66f18d41608d489ea3009c0098f50a65f3b9c07f531d8c6e0e5c029842706ce0e7298cc00707490bae175816505c923a645f89ef01c625fa473c8e711d14c5e8248984a5eb4bd44534b9f85fa0c045cf52fd8a06250a97ac94702e624f2977c52b014202aa535c0d902a128fe51f8a2714d54b9605b813d00e94b860238070a5af02dc03a52d3873a009c0e452d18022009c1ce50f988e243e27cfc26b17a5028633b80a3014201f403c8f9e9ff70bbc7fd510b8c5e442a963d0dd022e424a961c6ed257b4a741a252bb84e23fea95cc0a103a20c82958c07b00f20c6c75752a980f601e417782e8a53f009c012827aa51716fc8044c5b8b5e316a940c9a70a06268a938c02508fe458627c916109e549a64f985031411496e33e91c2a49f140c4f6524b934a13fc4d143d58cea0f52923c9a509fa269a921c3ef0a2a13ca91ec505134d48c611b80b1012535be2918d6ea1db0bf48768f60a45b1854347868d00f601dc7fd823503a148ae6ec8edf1bad007e30a868f003e01ec00680771ff63d440e84df58b6a) (ReplayFast.packedGroup 6 0x5c0a48fe5049a08b20a4c01700461cb207dd39f10120bb200bc017003a008c0948fd1047a090c7ea8fd301f635e40fd40fb9fa2090c7e980230402092c7f284391fbe10f47ee8363087e3f8c00b80fb1fc2090c7e9823d1faa09247ec80c3004a003c00e82c304ee0b8416a8fcb09be052438687110dfe20447ed88931f9e065436580311d7a3c5207dc24b1fca04a42198d888003045c0008da31ad2359c03383b91fba15b447c4001800a000401880fb1f9e1c0c92687690ad2300c7ee85871ba934be22283fd2376334626b850e8e17092c7f243cf8f064caa094c1291fa20f3c6da8fe4879f04a41258fd0874f36047ea419d876a38da094c12902d23f646f18d430253067404e8daf025108b66898fd8825308b40948fe51f9202741e78fdd074e15a472d43cf879e16040ee419d9f92361469741298e5a0274008812919a21c2a094c1291b0a3f22094c19d034a3f4c0d381291f9a056c0af8fcb05da3f6416385df1fa63f3c7ea822f040a2892697cfcd02be3f64697872d1ba934be7e6815f1fb2056c7e58129034e06946978fd29b0b3c5409481171b0a3f94396819d1f9e00c403286dd24ea3a1c6d38fd89b0b3c5408b8d850062374c7e74d859c9604a47158d351f9609340b28fd89a5f0bb4163893a845b076c04e822c825302747428fc91a5e36140ed801102521c2a6c2cd851d0b3a0c7428d2e9d0707842be8e829d0f03f40b292989d07453c7414e859d0a15a404e857d0b023f947ee83a71b5f04449d543a7813a3ae47ed8285074e3f841f08dae874f0d741da824d074e3f643b3816523ba4a640804e85813a396e0ee822d802208b2697cf151a5e49349848e5b1d073f4c1238fe49a5f15f47f2824d048e34bc7ec4da7847e369a72dcfcf03d2369a725ce4b1cb63f32725c1171f9205a47254e5b82ba396c7e44e7389523f7272dc1171f9a057c725c24d1fb138ae142914f1c17091c7e94de3a29e09147e94dd5849a3f926e9cf15033a4e5c9268fdd0ad23b7c94b8fda9b3b091c7f2823b1faa15f46ce4d2f9a5e3f4a6e5c23f049a3f547f280bf0866394a6e3c35f07d536d611e8da69b5f02e492280711fb600441ae81dd0ad2375407f4da986de0ec26d3c5df1fa9368e937932c9b3b090c7e88da31fba36740ee4da381763f3405b8f15017e3b747f04d9d84863f446c9c1a7035235a46b388f89b1b015c05b80aa9b1308f41218fd51ce63f4a6c2cfd7052e3f226c1cd830beb17d47ea4d8387c64b947eb4d818bbe3f922fac23b047a09047e98fd123023f921e7c5f5013e0f3c0138581076135de0af8e869ae3003c9474d4b887217541fa86b3004e08043e381fa9a870a5c7eb4b07960e01c21b9c43706e534be8a78d1385263f5a668c13d1fad32860968fd6825304a47eb4c918af24cea612c3c51019306658f92630d5d2fe635980ab211a1d9474141218cde0482574c5b715d12fb65c58cd11be6344a574c5b515d12ebe23891e896f7309462b491997da316417c8c26920b24145d7830717f1241618082fd174123e6253849d0c5523c647388f91209239e47388f091df2ecc7b14745a33e2fb2175c2f105d5096e98b891884673c448de422591522574071895083271acc7f941218ce219cc60c4103820643f411f9100820708ec12291068083360c097403b84be048401d8041266e34cc09d81211a92010612f874500761db4709403b8242040c31b825f00760a149b3825b04be18d401d8285057236a410180411b0204849b385bf03262dec6e84193846605663768107a52632ea020c25f00760a14090936704c201046b8403b82e2048412f8203044a350c01d933726ce34ac083813f1a4e0a4c7788d4d1a4608641228d40820f0894081868f0b7e041c2c081592689041e30686151a86097c090803b26ce4cdc09a82a7044a040c34785bf02b24d140ec8107009e071a083c22504be048401d93670b7e1a3c9a28d230bde357499b81111a8634ac02d8171040634dc11b80370b1e35dc0b68107086e35647f3840105c202146a58d2e8077040c31b825b044a10ec12f87451a861a3c2df8c91229e076c6e88e391b5208dc0c980c511de00ec79a86fb079a0f643638ec506ba3b0a648c2250876097c3a28d430bde016c0b881210206183430a868f0c2609842df82a705ee35c40088041008e07742c0823708564b9c1f18d770a1605b4083843709f23f9c18d8ca10ff6253c4c28c91142535de34386350c6e184c2a48e2a9ae34da49ad443b808a10ea6a1c12104be16fc5bd8d7082b318dc0ac42258242097c1128d3d0e8a398a112c2251a86097c0908d71a66e04249b34d43844a097c2df8b7b82e21a1c09584a50e8a4b146928dfb1c963b3c2a48d811d9610ac207853113b91d1631a8b7a844b0894090863504be080c3a282c11a8634ac6918ef1026a349a6a1c25f0c6a08943a28b7b827a0b0241bc01307611d1609081030c1a185431b825f04060aa49b38d811ba23bc46d4825b8266452a112c2190bbe20da090c63504be048410c87450572089414985df04b620de121824b1d39096e72d82471cf9089612d82251c32091441b4225906e1d1431a825f058204b411282451ba5089641b825f0c6a1d141608135044a09146d74225844a20dc0cb86150c1a097c31a874505720b0409682ad00b60a14088812100ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371e1ff8dc698871afc62147f78a5a1fda583c0b7160d005e0998016895b4a1c2564fcb8b7a469a1abc25f06ad3f2601680689f7b016c6f44f278b7e3c9a7d9c65123fd3e56059921289bb19cc26e4f758cda492202bc057216d3d9e2df8f6687b70ed41ed4f638b7e40a2624c5af1891197e319865e998b19c46624f5185e6418262ac5b318a93cee33b8fb29e4f0bcc7ba4ca78b5e329a3bbc2ef0eed1e4e13987929e3b1b049be4f158b7a3ef2787c42f0ff13bce793932495c30bbc5704eed815e3bfa5bbc62d0c662dda76fc0af01253b1e20d88609d7305f40364e8d809a0d9c20d839a9d1713bc8e74df98c3637e2743d3e123053a16460817313813a0e282838722bd2e4e7b0931106052e363ee8d9f05992cf6322828c901b0f2c4064b2b8b9a3a4a2ffcb030cba17fc9b54ac9a6120b92526ce770ea24b2a0ecca4d0cb62e345c98b3d06061fec3ee82f721060bf43da8659165639dc1388ac905e20b9498487f505823b520d7c1d9035d39ce3da854b0abd396e32985a704e20c6c8444e538b8243c2725d2d91d4538ae21c8d2c9c1b19a47a14e0b8b7e478a6f1c62f0a9a16d48e9887091e718dc47947918d7a1e421f6c08d07d9161617986bf0b09375602992d29ba70e5c1ce804d084d372e9638fa09b6b43a484e81171f5536be13880d90c1d0aae155810e98cf18bc3188c669b4f155c1004b43892e2d0a3fcc5430ff1368e0288e0c9b3b4a7c1b74d938e9e4b8a153c64d056240bc18a858d094a0a9c151827303b9362624b80ee9b0b15141544d83a18a41fc08b8f7c9b0305941934d698c7e2c0a1a9c31106a61cca6b3c1bb0ac1350e29191ac8a5f1fec297937e9a6b08ec702475f80720e243af80828ac318cc395867f0f721ce42b046078b6e06f43da92290ac3181c2b04cf585fa2fbc18187fb0fce14bc67a4d1385fa34343fd4cf58eaa3d82658ccb10ffe201c9148d9f0eaa33d456f4d0d8a1614bc8a4814121d933e6321830104d218cc33687750cfe1b6c44b873d0e9e1d2428691b919eb3d846dd8fee891b140c319848c99cf43d4888828920f133861ec839699bf038c4db48bf9a3e0a0c07189a28ccb19942d788c08ccb229c0dd858d117e1ae431a925f0f7a1d5439287391a3e4a6c45788ad0f8e22a412c8f33163e073417b86690cc932fe2d78d0c968b41dc0c9908c8ba7174c3534a758c7a4aaa1a9c6b706a60d448e086a890eb21d453a8a8496870144859839c94ef2d0c1c38b4494eb29d443a838114ed21d643a8a74812f02bc04b4cb7809a3892650c64f0d55325e19086aa875b07a41d643f3885a0fca649c76111f131ce2da85b11a21310e17985bf236530960248f3a97e702bc5ebc04901252de63288cb696df162c2e184188a732ecc5f944118a0a110c2088538912706ec449828295eb011492847298e521582550c16d08492a5e2de88f38d7a1a4a478c5b50b5e325a473c5af1885035644a9261061a035498482ac91330e5424c47118bfe46aa2b1c7f70ac618f467084250fee2a5c3fb88e719be16b431f87f717ae158c18f889910861c4431c85b70b6a2bd464986b323fe35e490a8bf891cf1fdc5b787f72386337a3fbc5630e2234b22b1c63d0c7617f42fc8ce719ea33bc5bc8aa1037609f439a87b90ac61fdc2c78c72912743cc2b147118e2218ec67c863b16f233bc31d8aa10b5e17f40dd8c488fef0e142588cbe8f971704117823905e23e5421347118c7a17344fd46cd804a1b32385c0e312f51bfe07189788beb0f2c2c0902a8bcf10b420b83f68b4301f421b92c888af115c2154589a132414c08a8fa68b0b097c1a8456d8c6a19343e582a70ada3c7221ec4730c7612641bc8cc2845b3ee415c421588421fdc21441c1822203bc6d241a5819e054a094c8e711e20c0418388f2802f010c76340058802137c0a387110e1e1bfc37783e9000a020a000c001050a04a47418fd08003360c2d0822d00023f5421e80c0800304a47e885851f9208b40008d9d1fa500062c48fd902523f4400085851f92360c78a85a11f9a045c00b81a525ce3f2c69a802b00623f3c10a81c08b1309346d38fe4874f19a415c400180023f44094c23d04960e9a000c5a11f9a08b404c8d831e2a04a42c48fd91b963f840008de28b4308b405d85f48b13344c2c28fc9045a360c78a81e124a63f3c0f48fd5017e02ec2c08fe11f9a3b747ee45858b1216147e845118a6214422c2ce730b4249fc1168585017e3f846c18f1507724bb46c045a18ef608b42c280bb1f9a02fc7f08d831e2a12a42528fdd1fc60ee499545859faa16142c4c017025232846a1810e869b00cc1dd8068845b08b41a68585847a3f4221ec5dd08790d36116834d0afa10f61208fe4869b08b42c481dc845b3f541a6843d045a3f4221ecfd5069a017409485851bd210f4385458584863f4a020c033077601021a6c5ef069a04a42c28fd300f6179a2c2c8931fbe3f746c18f151fc20ee41a6812904863f449b685851ca6163c2d08fe491270d34094807d0bcf394c449434d9ad2359c6128f8d0bce0d32612c5e71ad2359c2ef8fe50bda1a4c10b8e0a869b0d347eb48f9877201a2449cfd10bbe1c2a2c4c1a504763f4a000cfd7050a0a5c14982911f9200047ec45858afa4db216ac365184908b62c08d9303b905262c285890c55005e00b802303b6) (ReplayFast.packedGroup 6 0xbcc4d4821b06f201540d8897d176219840528c5682931a3c34281490559086e179812908f20bc48a48ec10b06130c25e800b141e26a40a58135027604f48d684c1237e13cc8a8828b06ea0db402e8141050a19f481f868f0d161a4410182230bea15ec2ba85f31f72105420b8055043617241de8bed16f641622e4d0d10b3243ba1dec3bd047a40321decef1137a0cb484f422393520e8c1de414b88f204a434786850b0646b43c982f122923b0409a813d097a130426191bf09e60bcc145843506da0e8c02e8141207e094411382231af2052c014805506f215d43f582670b9226a41dec97d1422198c3ee87e30fb61f9c6cf876b23461d5487589cf137a0bf41de8919066a14c468045c98b5e26044a581bb21d24fd468b8c2b1b2631722c1c66911e90dd6094847905e2452476091bf09e61a3c342816514d60f2c3f5428b8cb211e4347868b0a4635bc6ca86ab21120c7c2798ec106ea05448df80230b061562094c2f105e61a2c8a5800b05e20bcc094828b0b92075e17c81d68b930bcc178800b06463f8c26b864302e217242968513097612f415d80ef1d1a424c8bc8ef32099172600585c913d6002c14586430b9227d417982f1025205cc45b898f0986161c4f945c98c86172417982f1001604a433e84d70d36451c261826b143e266c6f9859b233e36ec5c6469b8c86172414582f305e2002c094847909ae1d4c0b9869b21d6050427a850b018622b426187fb13311a6e17982f1001604a42e4826b05161d1c985869b115a130c18189988d371d2440387470e7e47e4125869a8ea709ac26b89930186142c8a4814121f61d1c903873f04fe3d940898ef28c870bcc178800b02521724145867d08f2135c198874f0ea6367c3d690eb02822d8427a850b0a6e282c06189928b9325b417982f1001604a42e48587130917262e484c3130517262e484bb13051726179818b001603bc14582f305e204a41918fe305f222ac15b8e8c8b0f190c18387fb0cba142c3ee91491b3e436a145c2f305e2002c094847905160bcc4c48587097617222c3c00b0b0e0bcc178812906463f8c0c589c505e60c1c07782b71d1a22c2330cc590b5e317a2c3c4c30b0e172617989c28b0f0bcc178800b025211e4145c9890c7e19743ee87db138a367c8d183070fa23f7c3e441299fc604a44ce42338cd240c2094c67d051625bc09484c3130e08cc4d6412981de09bc5d5818b064640c48269147025205cc5cf428b864612ec25e82bb05162c545cd8ba506e309bc6f9428b92de03bc134826f204a41341458301165e30ba137c9a301c622ba119c9b1135e06a618085c90f99030e17c826f19623cf202cc4791956148c6b790f12111002e25a800b270a0bc425984790d1e1a2c06180590a4636548448ec106e246fa02cc2f301860bc447b80590d0a1a3c0058fcd110a11e481f81a911323f8c0148f110466198406e41a9925623dc17884b3018612dc17987d9035224b2182c149055106a60d4934f01be3f8c2508305229203d40b282a31796161c1268db4925b002c17980c305e223dc02c938508f240fc2588fe3237e14946bc8325045e02349774325864a3f9c151492b8966165247bc4b711eb0bcc1604305860a16bc4c0893111ee410c499430591be24ac496904311e9030e17982b905e20bcc345914b064612cc0618305179704442588fe30316372c9a78e8c860b24142d78981060a28744a591d71359030e0058ff9096e030a182cbb31a2d030e34882f305e21a2c8a5915f064611e40948bcb0fb244440d490dd0186424c76080cd1d1e13d20d4c18b18da2d82061c4b3269e3e84342820303521b7436f92750dd637945ff80c32032023c07541a9860a44e40f081db034e06a47e74bcb890611e424c8fe308362f2a8afc3230966120c23c91d109e613e468e8499096e1284760818b22be36940948bcb21ba424c8ba8fa1083a3b748bb515fa7361c8c213514b8a46365432886ab1fb7059464b4e8da09a4374089909297970c8c094904d212640640628e1e910b196423c827324663f8c1544217a2b61262005c47905e212cc5e580df0932457c25a84b3110a0bc425984791796037c24c83670736002c6de8e8d1fc6085c1178fdb1fbb11e481f85210a4a35e210bc4791796037c24c868b05e20d9c3488217170e12cc23c80df09320d9c1cd800f1fc612c48a484af02a20b5461e85f297972f2c250915122a52f2e1788ff91fba12d44f28bcb096e3f8c23c91bf229612648e886cd170d452e17884b308f2452c8afd15b22c1452e1788ff91fc63f7425a89e5179611e489b91be979725d44d0826b20864c8c31f8bcaa20f09241229128a203437c8708f5f217643947ad835d007e324a87ece85140d43e69288da4a1e34dec2794d3585fa34d497150e9a2624204133826b1e76261a85bc5b1130142ce17e87faa13b0f2c257508988f2148c6ca86510d5640ec841c16514d541867f1889c9ff316d47f2c5b1141d3f8e2528ec1229124667a98a12920b241448c4fe18caa192c2ca4fdf828246827eec4790a46365432891531d823f6e8a884ae96f72dec17e863b26462cea7ecc61d0c2a188c3148fe89faf149c9574b2fa6462cba7eac3070f913f4e55f920a9fa305cc5c940d584ea03524abc50312ad3f3e31b90f89f9b0fc49384eab82c23aaa787c3c71e1d)) (q (ReplayFast.packedGroup 6 0xbf41f289831186286c13580c30ede121c4cc80df142e22643c98f251e22037229cc66d14122104416437588f213d417982f1001601642858ee50cda49a43f692b3135e270c17e869f0db617f412382ca86df037440a432599ea25ba12dc47900ba13d42858419049a1fea02ec2f10016050402e850b103a096c1928bef05e60bc41b7897b134e26ec7a9923f202d0dbe31d847906de015424c8379137a330c4e0436f8a060dbc4b789771fa212dc455436f8c7611e4689928109320de44d48cc313590c9612d868f0d0a11e4178805d0a4a29ac315854b103a0bcc0ec800b064a282c28189f509320de440b8a12864b0bc417981d91362096c005827f8ce62b9212dc2f100b20bcc0ec8a1f05e20174285814100b20bcc005825b096e26bc4e1898321da2104504425b8cda3b9493487750fda1ffc95989af13860bf48028fee80bb0bc40a0805905e60764005805d0966130412d9269143e17d40ec8a1f0cda2cb41b78b6a84b711e41788ec1095e017426083cd09660bcc0c5814100b20764005827f228e0b0407781c104b640c213fc66d06062fbc3ee928100aa33d40a5832516c501761ba847909e60bc476084af06da10d402e814105e60764005903f0d1e1a143f7853904ce3c4432186630fba48a4330827f01be1a6c5f7873f0296015444c91508e7f4a0491e889913411a6e17982f103b226c406f82f305e2076400584790ce62b9456888991426470c97e8aa88cc3367c4c2828b164e3fbc59c464385e60bc40ec814100b2002c32189830bea287a321c05905e64fc493445f58cda18cc3f692b31386405c4d743058d1e1a14182453986da10d476085f50fde420c151437585e60bc40ec814100b20dd44c1853917062c642c38b268a730bcc17881d9130a002c17882f305150dd617982f103b2403c02c800b0c660dd429c8a108b93343467c45398a720ef46724539983a31340a58d0086eb07648078375141214e46108c510fe22f9229cc85f17de18ec99180df0a724a0421e8c1e8a73052c2c38bac86eb076426b8375077a26bc4cc89c3143e343406143bd877a18fc32e87dd1b3e14e44d890fb138914e63e88a6913390ef64c3899b029626221bac7ed0da24acc985866306ea2e9429c90ea86eb26bc3e890fb18c10a2e4b78cf512e1076634585231b2a19440ec405985e20bcc345864b097601642918d9503b31aac1458fda80b30bc402c800b05e607644b782f305e2002c02c81d9096a26c44d389a30cda123426188ae83b319cc25a837512ee0c943a784c303b10dd625a8593098618cc339837513b226dc4f589c9099e22da1bac26b0c6619cc92b87ed0cfe225c959875501c6412469a88b086df0c943a781d9915626144bd81d912e10c9631893650ee9076617e921e80b30bcc178800b00b104a63138d8480b312ec261818b096a03bc3348fe30b26192c23c868f0d0a16341ba889d1b4a142c29288db064a4c9c1f2812900b22604472848711c104a602a890111f623f465f890280b301644938921090e248a02cc8db06de016409481d886df233c46688d311a24bf465f432594d648240a8421b84d606ec62441d993e2121c4f74129a01e04a40ec8503140e121c50241d98c6619fc3aa825725c504a64d68487135501664fa900f1416140c6b38a1280ab26dc28189ba8017002c2c980550a160bc4094828b1ff20bcc02c800b0b1e002c22c822305e2015429285210a1604a41458479207e0bcc3458691064a16bc0ec821b143a10643fd85c305fa17cc4408d78864b1164285868b0d220c942e185f3044e0f5c21543258832284a02dc36f0fdd01664da89e700b62792005c0590016130c111ca1b0b5e2842005c2f1044601547f185250a42144c2858129051619640058479207e13549e283751af24f14179818b01de0bc47e6867d207e1a3c34286910cd216346d28d851e22023c192822f00a610ac22083bd0b0716bc45e43bd924624bc49989290c8242d21bac69105234e6c825822da58a10aa111c05900aa0bc47f1851302520a2c32c800b1ff211e44f284c30b1a03bc179818b05e21a3c34286691b0a09cc11180751b4a244c2d7891084473c8481b405980b203b632d859480b742cc4d0405985e23f8c02a850b02520a2c32c8ff905e61a3c345805900b6189c07687fb05ee15dc15640ed8cc2284c2d78981044609ac6164059936a03b485980590b5e32ca076c9a90b5e302a02dc05509421494290850b0252196423c903f0d161a44076841916de170c02d8fdd242a02aa076c2f11f9a0bcc005865b00aa144c26a8fe30a4a1484094828b08f240fc34786850d22275c076822d1b1e35e4192808f045e014c0278045085639ec09f422d85e23f34094868f1e76015425085250a4211e481f82f3027a04ec148908b0bbe177411680ab011e030202ac055025211e417891491d8213cc8df83750bea0a8a111c9810cc61f743f392291b3e1d5413e89ad1a6a06ec559421b8b5e198462e8bfb23ae29b20a5cf5d202d01561ba847909e604a417891491d8246fc1b6805d02820a2c32c903f05e645442c184c3235a052c0a482671e22023c7ec8055045e16bc0d8898104fa1ce43f386631a2e30ac3e98c5c80ab04a423c82f122923b048df84f322a201741b6903f0cb20dd42c191ad02923c440478267026a04f426181410516) (q (ReplayFast.packedGroup 6 0x15d433189850fba1f943f384630f121e543d680c7103e0de401e837d0702039c4ba86f30d86073c2718bf10a69073e28586ab0d4e0bdc2e1825703ea073c127446381c201641658659001629c41ba86730d162b9433187dd1b3e1e5427484630a161aac17b82cf0b3a2602198c0e1001625e407084c11156038402c819909820cc41658659001629c41ba82f312e205cc2ba853913090cc65b1870b11b90b2e070833112d90666005805901be0384238849906f229c44c0897d0c5a1e62070c0e106ea0bcc4de893d037638ca070c0e109820664328800b00b203842598af9090e0b2c168448793d622dc191c1730a710bee3d4874f02e614bc90f42cb833203841ba826b0016120c28180e3098222e4453848f11d241cc236826b0ce618b49148d9f0f2a1dd468f81bb0b0d06661ba826b00b206641658a0a8333198c1ba800b033215d43ee922915fe347a0ccc26b05962802070c37504d6002c243832301c20664165c2fd06061f743f38d9f0eaa0b2c11d92e28333275c500846d14261b5c4ab40e180160dd413580e1210203964fc81bb1289038619180e501c2002c02c82fb096e2be41ba826b0ce611b4331908115ca1f746cf87890f2a207c2ae89cf06fa0e040cc8a0d0b0f283c2128f3705ee142c165859d09c5066633187dd0c5a080c31e8db90faa066436585ba8647121c17d84b706ea002c4f48575064627d22bac50d21650c8e24386630fce1d543f287ad0fba367c1ba826b210206c417d84b70662263c4e488890aea0bdc19182ca8aeb196441f800b00b22be434586ab1fe64e2c2858527148614d46bc908d13b2110404687ca8a73198c3f287ad0d164dfc297cb7d0a6d121e17d84b700b227ac02c82fb096e002c57c837504d619cc4fb866315ca1f743c4881f2102157450143bd8f4e1c6c0bb42fb86ea0ef4243817305f64dfa243c37504d6121c45e448f88da36e446044878e3e42021dec059140601641ba826b244e42021bac05905e2269c178800b00b2491c179899d06ea12dc198868b115e05cc4d289870cb20ef429b8bdb0f561ec44d5930b0eaa0c0c90f89b105ee17349c543bd8a1614344d886ab05ee4dfa1bac2f106ea002c4d28059134e0bc44d48cc50b5e26b21bac2f113450cc61ba833100160bc402c9247134a25bc5b4867122620b5c2ae89a886eb0bcc1788331133a002c02c9247050a1a2c4d389a3096e22bc8cf81730fca087c85e87ad05ee26c429b86511fe6142c64b433185e60164198800b138218fc5af867306e32c0c2d789bc86630be48cf87dd0fce367c3aa9195064708ec19743058e721f9c8cf42bb917a1994455428b80ee08ba137d31713e9096e2c9899e829712c40774059897a0162061c0531ac101762ba8eb680b3002c17884bb097212c402c805d0186052c4ff81d713e607644d7414b8516492c1b889a2818725e44c1897712de25cc31d8b93216619740b8850b0fba1e2440f83810f2225d202ec059096212e425d800b05e21a2c426805d12f226144c1897712de25cc328851b0d56030c690863d1e6e25fa061c8ab12ee030c17b88290fba1f9c3c48755103e0cc41c08171022625d42a4844d063e4cc44b6405d897612e442680590962002c178868b029627d44d189f3116e20fc328851b0d4e1aac13582f704b6017432e87dd0fce48a46cf875504fa0b2c198832f036207bc0b8811304a215242cd822f0866263c059831f0155017631e805c84b74c3c31e8f3713dd052e296814b13fe22e44d285630dfe4c3a0a5c4ff02960dc44d7414b83b2052c0eb41d9a6964d520a5c26b09fe14b46f9904901ca038c07086510a361aac45982f701861f743f392290f121d5413e881f06620df46cf82cb032e3922061d22f00bb3cdc4744059896212ec00582f3137226dc4e18971116213fc8db400b85e20bcc02c81d9001612c402e80c3138a270c4ce8971116209ac66f86d2818712f4005405d801612f417884b116c2050417981d900ba096c06182bb04de038c0a589f484b7017417882f303b2096c15dc98512de0a2e18182fd0fce1f343aa824125c5096e17882f303b2002c5b0814100ba12c425c825b26be26c212dc3030da6052c3ee86091346267c3c4848f070a26a2061c8c51156052c457405d80b20bc400584b1097a12e45b08ec10a260bcc0ec8479143e017432c91bf113a0b0406141d7a3f6230a061c0ef1d820c145358daf013a01d46d288c280bb03bc19182bb1766230c8268ec121263a3408a860f1ae23e82005c2f305e20164005805d0cb2030c0eb866d04b60dd41458cf5130e0c0429782d686eb075c17982f10016016402e8659018626742c3898884b7075c17982f10016016402e86590186269c2c3899283af0bcc17881d914160bcc17881d9138a0bcc17884d7001601640ec805d0c721964061825b03ae26c212dc985138a26c44cd867304d60b5c98783bd043e36ec2cd40c383b2287c50489831386135c06189af0b92266202ec05905e60bc40ec800b00ba096c50f81d9141626c44fa86730a06461a12dc05d00b20bcc17881d90016096c23c8985136228749af80df09320de440d8a1284b7076450f405d80ba0164179825b06ea270a061c9af1306030c4cc437586ea0164178800b0d1e1a144d7847909ea142c8d79327207e135c7f184b70a7221444348fcd1412) (ReplayFast.packedGroup 6 0x27063369240937719b43378d10935719bc6114807819a0aa2189c31301551fc63f889c88663201c1988c628bd309a42f4499d93aa24ec4e7899f12e6475c49f4989a0d2255e8ec82f702e233c249dc1d913ad1f262d78efa859b0c1c8d192b30f92142c16681411041213e360884e81cf039c5c34933846a068c2ae492f84e205ac0b380fb0559246e84382ac8fdb18bc99c41d983b212d43f689d491eb098c90a47ed85f61fb44e781d911ea25cc8e3895891eb310c4e547ed8fda0bec18a87d88fdb1fb447a89cf0f32262c4ac89cd12e613f448d47ed85f6076431b910e8a3b09a453a42fb93aa24bc28e893305e21fb40ec82fb096e242a499c6b303b216b433a8486925f1acc0ec86750a3a16b449986750d6616b4497451d9276273a1f6c51d07d924ee4b991c3127d24ce17a8486925f002c24342fb8d660bec47a89d51366273427e89cb27020bdc496c651210924ae0f98c8485f723d478689cf1366273432886b30f321fac17d49298f661d2c642492388e2237206ec0dd113200a2490c9cd0a0a271a40bc523102d246629380aa92232444489c91308020ffc80d4913a2fa103c80e4911a03e4624202917e920f0c5495c88968ba7194429385d292073e047f9923892030de447dc46b0f350bee3ba82fa91ef05a425748f58962076222ec6b70a3e117483a88888fb310942ca445d84c61adc22e476b84c60be67d982f888bb20a4444845c8de7145c3b541d983b22722246c1b91cee09643de8725232507660ec87d9139e1fac261848c891f1bcc24745c98de617222cdc6f30b35161e379858686df1bcc1b743538de60d4a472c6f315c123863798e4a8b431bcc2d048158de6205246ec6f319c50be637982f891b71bcc94848d38de63e62467c6f325b123363798bf8918b1bcc6c748c18de64bba45fc6f3234922c63799090913f1bcc589425d8de6097244bc6f320ed2226379908c910b1bcc89548818de63dfa438c6f31cb91136379844c90bf1bcc78842778de609da40cc6f31031215e379885690b71bcc96748518de637a2426c6f325b5210e3798d7890831bcc782483f8de63952414c6f3240902ae37980aa88a31bcc22840298de600a20ecc9d503b21f6463389cf0fe21fac414483d85ee2de2414c7990da24c2c8cf922f1316341c4e847d9897612f445981d90fb227548db89728fb31acc3ec85171e6e36cc3a9448d8f3225cc4e6848d1165209e1c38906903b145c0448d1509ed07660ec881b8a463cdc40bc65120c1201e28389c68fe3140c4e646c381b613da2fdc5c123c9063e28383870d8617e42fd885b031d1f4e9418df083b327243e989cb12e6130c0ec43ed8de64d7422d85bd0d66147c6bc85f307da42323e9c7d313911fb62db89588fd716bc4e947d3939e1f4c3ecc4ff13951f4e4e985af0f322b944ea464387ce190a3e8c2f306b11ec631e8b028f5731ac67b8c788f3319bc4e947958a2e4a523b5c7330c1a186c35b831119421ab41778f1709e60f542de8d4a8ea719448a48f8911391d26170925c8e8f0d0c6bb46f39e521bca39fc35d07111c7e2de84868e0f038c98746f3909a12cc37946ff83c634f2379c4b90982210c428936f107a140c6f988268db7045c0898d268db3144c44e46d78ce24292369c5c104711b2e2d987408d8716d4741469fa22a43d42b5911c8d371af423085f285c718ac171918486a70bbc1888abf06a5199631e863f14b10be65a2907716f10a3617c828d0db248ba330c40117fd190e8648639a442168a318cd3b138518269278a028307060c52345f5801608c22e4c079113d16ee17882e48b3b100422293210109166e33b862b0b0f120423f802886df18941b744578b82115a2bac045038d157602581c68a7314144a3453588ce17ca297c66d0ce630ba274c15305d9138e21c83f4891f01ec8e542df82ca0b7c53544878c6e1a4a231c2ef05c9107e00c915286fb1e2c1baca51037206ec56643318a0e2722168c9f30a0e279215dc02f0232019212dd3f91cb20d1212bc427083e1082111cccb161216cc68740e78d9a3cba070c54d10e1016632985171a9d002e07382f101c226bc339805900161fa412b82231422359c4a6422381ce038411142338c82143490e41d991663e7c4cf40e7898608cc0ec800b00b21a2c17884b515f2192c198825705a2096c4d188b701ce48a456f88bf03764dc2073c1730e9e0bec073425b85e2095c19884b503b208cc168825b057605cc0318b8101c61c1a168c93b114e3e7c4a1425b85a20dd45e9826b04b50dd62c989c885a3164c4594233866207640058059096a095c17984c313d2062c07788b902e6038c11941d980160164178825713ee12d44d389eb03b2130c168433180160bcc4dc82f301c20cc44e184b5136d0cc607082f313860bcc1788257133a130c7e081d8864719c43398b2484af095c02c800b14e2164c25a897312ee18c44be8cbf13010b2e317879884af03844c1424f8d224dd20fac16724b9039e4d18f6113e9038607380e126be0dd20e7c58f1399066631e8b7281cf002c4bc805912f60bc44b782f312e229c42ba89850ca2039c19188aa81cf41cc070800b12f21e249aa84b712ed03860cc80590cb60cc426a80e10332002c4bc8977022201640708331059619640058a7105e60dd4345869108da25c44b9897b126e)))) (q (q (ReplayFast.packedGroup 6 0x14044d2479596de194c02c85170f2a1b0c21c83f5103a2736012815092cf25e427f8976918b251427f894280b30c6c02c45a38f6a072c8648be10b4520564e689ec8f374a3440a88c489b3194c65e40c989b203244cb4705a38e254a26cc0c909b1181612487cc89d727c42818a068923471c4b340c981921c121b8c6cf12950c3e3398d68846f181424841a980323b2208ec07b00ee08da07ccf351ef9032607c811d097a18fc33784b701922bb4581411d81f212f40d480f9023a0c3c2de800b0c7e19743f387550fba367c33784b701922c0c2d789a90f3613aa0d4c0f9097a03e408e830f06e216bc4ee81a91425277600584850b7a3ecc0c988430156023411c879b836244c44be4371896e1e6c064cb8d01921822187c0f9097a0c3c02a866f0c7e0dc2480c5530b8a15ba08ec0f9097a04722adc5b114a112162df9340861f12dc07c411d8c7e0474337927b22e62c0a08ec30f13be467c3ee92290cde18fc2d78cc30ab60472187c66f0b6212146b4830f1456240444344858cde2772187c66f061e35a45aa80c9090928662d88c0893bb16c42838d68939325d42808978925f2f6c31548fd88e63d54410483d86f20b2a3cdc63f143103e607c899701f21c1631f865d0fba48a44c0929b2626252a36bca890dae2a72367c1bb253503e607c84d992da265449c854f0b5e06ec64a446f9f82337c47e433584a2177c41e832e843f16fc1308fd9046103e631f865b057e19743ee922908de03e410f937120ce25f210fc97d0c7e19743ee922920ce037c94d87e70eaa196c23884b113ba22640c58c6d0966494419a90bd043e3d7c2ca82f703d2109455744859392330207cc46f0c7e19743ee87b50cb60afc83180f90dee196c31f865d0fba1ed483190c906f2121436785af039619bc15f84d91ad11b3e07781b1057e062c635903109aa0f742c783e3079623a488081d303c2431207cc63f0cba1f743da90c924521f8c33784830962156c07c818b18d616fc0058e17125e1c7c2f690d704821f2226cc5bf0d7a317422d8fcb198a0f9469285a310fa170c2f9822700761a4a242c1bb0237046c4a140c98c7e19743ee87b520c643240e585af245219bc8ab811b019111be31f865d0fba1ed44de906312e206ec49e43618cde2b92144ca27147e06e455d4287a40240ea08eca2b1ad1046e2d7919f0fb619bc31f8269090a455a07cc4710c7e19743f287050fba48a43da866f0c5a16bc2a790c920c635a41bc855b09621264635818b14e2037c9bf84d7115600fc08d811d01ee03e4144828700be360c3ea880906c211bc86781970d9d032601f854f0cde419c0da879b06c20324367846f09b22e7e2d182471e112776337863f22e612c45cf492f8b5e19bc3168a2b0ee92466294891891f727744ed455ba2620de42ad88fa91eb16f447a4319863224ba665c63321a5241e188890687db145c1f645358d7a14d2146c63d05191c462fb871097b718745ed474982ca1d22662c45b19a532de3288fd6996302f47554b6f8d6a2dba656c2dd1fb111d623a8cd691371a14341889b046d328631990ca8adb0ac42b64885a5522212394c5b70e5132662818b0299270bcc7b348e78772324a1d6c0310759227e33788e68e2319ec388482f8ce620ba2a8cabf113d0dfe1bf85510abd32260ad884098f343f42d78c6d937a22f40b98a0298d73fb44bd49018cc61f7491487b50cde153c48090c898cf1af43e34b2d8b7e23ca3c3c013011e01443c34b1996320fd405480f516592f6e3148bdb0111243e1c28383121d182e1bc90c8890b18b42a78cc3090a182a5d6c67726522eb2631c9fd0a02278a630ce2f0a4e225a62fc6890d1608c2502c0df238927be4f785031409277627e89dc96d32da44f74c5d92ee141c4ba4c5993e2141c4f14c51a1420d52616c63f0c7a2f9a610c14d183e13dc3148666983f053427c4b7b85e616fc5bd8356983b064c0a94ba98ce619bc5324193863a064a22ec6a508b92d8e0a78c9896ab2ea45b1850716a92ff64fa850713cd26d64db85071369216642c898e8a7314e44a04bfb93da141c4ef451982fe14625fcc04f00512ec62d98d1095e32bb45784993931a14144c942d385a6281a5c0cb8112852a365d892fd15192fc644b85d4972718645c94bed815e08d25f2c5c1090d2f6e28b82df1a9d2f4e3d68bfc979702cc11a49238c6e248a5d9cf95026a1262300c9f90a02277a28dcea30a363c7444b448b8c02122a5d8c503128d2eb623c88dc97572dec1184b9f910e2c0a5cdc63f04d2038c9914b938c4a145c8788794971b4d944bb4b878a463b225c1d0150a16458a5c0c5071281146628c854896272c4c0ab4b7d82da14aa5bdd26d04692de622f844f01552dbe329831f0a3e1aaa5b4c50713c12d7e2da85af19592b260a091488feb09c456487f4968b4c249268230935719cc4d54b398dee40d257ecafd0a892cbe23884ae965b208421b8b18964f009c0ff4b1988e64742522c7df14892c5631b867708e618aa589d39109592b86229846501552b3618c80aa9567002c11b4aa9a132045c7d34a6d884e13cc04585868abb08c42ae823494d7108465b842694d300ec93c4a518dae27a2523c10b01d520062398800948705b40554a0b85ee055a4ebd02f087e3a4a4e6c4ff13f1200631b86771001272628285031911) (q (ReplayFast.packedGroup 6 0x221c49a84c90c7e2f14569888d174216e441744c9910e24d428a8887160613243834515910e145449acac516ae2c6c59485b9061d242632d831125520bbc35b86511f660be40c9835310520af40c0835491e7063c6818bce8e0f19cc56b45159812197413587dd24521abc4b144f18fba1f6c1bc8ca0831f063c28a84f113ce253c2da91c28a2b284c0c7c51509e2242432d83571e4e07bc0c78a5f057a1c1c4ab88f3188624d44a048f395c223ca4abc3030fca1eb43ee8d9f150a310c50189a913f2255c7024a5f9e8616148f080af10ad1c1e186889519e24784644418f921214542788707031e2a94621894197de396c29c418f8e0e063c27889358b5e16d44a091d7181523ce6b091d713411c1e28a888711e5063e484851509e21c1c0c786371c1d05f60be8cf0831f0c0c3ee92290c7619b493d8935160616bc2da818f0d9e2f1a49ad27b11e718ec33688b58dae2c0a383c2af061a161236bd173141d145627889091e4e12f428a8a910dae1c1c49a89408e0f18ec45a88f301c61c1c82081bb14bd23ce60291d715011b5e548890909e23c9c25e851510c2097c2df86c106064c2c179862d0b6a2b844798c43126a2f0c36b8a9b07ce2512570c5b5154b470c5c08bee952324242788f27097a1454542893512912a169b890431351145612f85bf0d82196c54282bd061a22546788edf02b62104007914d02a6319c28a861309e52a167a1858502fe210417b8455225a1f3251cc38716d913c6278898492b721bc2e187c8926b0bcc2df825f06ae3c9c4798fe710c233dc471418f954a2a240c78a9089e32424278897c82fb05f457044f1926a28ac278493585e616fc12f83571e4e218449a88f324e6238c3b9884b03c624da49acc5d09e313c44ba4909921224d44ad8ae9238e470c51c495b930a24d64848a85012a24d44ad8a28926b025449a85b5012a33b2542c9091d0e2a141818f050fb92a164848a851d0e25d418187dd0f6a24dc6798f17898a25ca743cabd0b6a33b45104a85950a24226c9cb59070e2d9a542ca851b2602544adcced0b6a256a6c9ce8306061f743368ca312a1242650989631d0e0c0c3ee866d0c5a24242588d929e23471c4c24f058cda28ac6514efba1e64fb2542cb8115093bc67b783b722293aae1c385669d0f2fec4848bee9d07496c62e4e5b97de470c1054d93910e1dd2676d1c312a132d665a932a993b16dc6da85b50d9e2af2643cc87193928c66c98a3089a313442ca4ccfa53e4e1a5e7c65b09721652245cbef14250e062838381091520e648d8bcf1cb51fd60248cce891718b424587dd0cba17dc41c448b8f12122a36cc6591fc61b623ebc31b0fe9156e31686630ab62b94338866f13f918963eb8ced1ee504a6312861f025106be13981ae9cff05844204e7b861a0802427c2af109d39762918b749cb302dc11c46039ca22b92264c65d0fba48a426486af1326180c5814e559606394633789809c972fbc4c24cd782fe335a58cc6cd1631392698f93469c8f45d48bb83b91f4137ce3cc892115c937a60b380aa8917122c3ba4ccf8402333a48dc91b273d372e35e91b0979f4c245e74dbba61237c26dcc6c1236136d62da85b7159d364e2da85b71451302660485b915ad2a1631d866d06062c0c3ee8a31194616d45144a31946216e45424d8fa47a26826c2cd25258a108a116cdfb0d223494116491f923e0f9c48a4d0f825a12ba219c43308621ab2676c7d71f06078c7ce4ca58cea3292666cca919da0f9c68742118422333458f49299252418a175c2eb02a517868ed85e09af319d47f44d77830224626b0c949128e250c0c7894086df189c1b74d4f837233026a5c31702a1349e226842681230044048443b8876349c03747ab991e1eaa23ec4390d4d085e23884b3042d0a1e23e82869a7f129464b4c2b8ce619bc6154b0f961e0b2c5844b6982be1aaa539ca730c7a2da2539c62d160619742adcc5914e64c2c2ad48f9806223e269cce470f3239441dc8d389a4f3c841524ae995d2349a69ac02100fa0264823825708b20e7227fc95d09fe257a504c9c302e62822693ccab0b722c2a690c62f241931fe6188c831eea2efa638c1fb05c9242e63f8c6507ce31c2172c2e502ca479a484c5b913bd209e4848827121534567c484a5104130be7af8d1521bd30a66148c2e87ef004c013807d0b360fda667d2310461323e6478d21199d2d565aa89f29a430e041c28ca8991f0e0c1c28c8e910721940f988829a2f140c45b4d15876e4382660c62f22692a7654e8f5e984f19cc6134c9d99820e0464e4c8787060e146434d138c7e3262688ce7f0ddd222e1db912487f3222c01283f8800b031c0024a9f953e2ac2672cd1119ca0edc1dd918e9a2346347d683b92315343643882009a0f4f6c82e83b720bd34067968f3099f300941ce43c9987a0f2267bd2bf1095314644b8c5099cb3ebc1da8fb099c73df489e83b92281337e028839c99af061444445478a8e34fa65fc397157532f688a83b922312a7654e90e498d72fbc54a4be19ee63ddc1da8f708c7318e48314ad9805e00b40004a5595b224741da8a5495773a1c55d8f571f4d2a7e54583e7153d2f6e2e0833696ab13fc4ff4abba7b20ed47d14a9d8776437a528c62f197d289e39081ec87db116c1f69002940f141428089f68ab7156c4ec49dd9342) (ReplayFast.packedGroup 6 0x97c22c895a83a310f40a281d10a320dc428d8c5b07da253a28dc98704d631240dd8938887b10f431f81d10a3205142ad87e30cb910f61b8814510ce146c59041d18a32074421e85398b5e19bc382863f04d231544b08c9912b910f621e81d1828a074429c851b9f66146a29cc3710a72261228cc9810bee265a1f6c5c12686097c1f68cd70a3117de56d91308bd30dc44c24539a38e25aa21ec95112de25b44bb897b0b6e19cc689437186061f743da837120c606c429c87e3028a158c18187dd0f6a0dc483181b10b5e14e417981450b82072c3f1865b0c5e1afc12f83571e4e156c3e481ef011a170c784886f07ca113c21e871f0c42055c42b8f4317660af221ec3030fba19b421e82f30cee378430991610046324a2b1c67905e61704854825f1e4e1f2404685c310de113c6f088710c2a33c42e482e68ab70bcc2e0825f08b6256a1b8c99713020c0c3ee922906e114e618187dd0f6a1bdc831849189222602283c45b09a24d742de84751026095c1f78828898f2f344a344c592be13f44b0443d95f21dd2201c02502a50d8631f85e900b105161b0814500b206c4898898c86c305144ba42fb8932013c6ad80ea828b0514169c059036237d20a2c96d0c7e01640d889810a9e051202cc05913be0b4c17d84b100b2221c1b08a0e870f19c457243818cda309a169c38100b22fec1c3860301360b4c9b8438780b21b5a1c0c05917f60bec4be809b097a4dc217dc0591fc90b4e02c89ed070213046f941f780160bd20bac7f5205101660ba805905a607dc17d91c30a7217dc04d837901be47145ee8ae483ef01640fb42fb80b225d2169c4b102eb01640ba927b13c609fe33785af15c905d62fc827f02ea19f45fe87950ab505d613f80590bf205d468289e682eb01644f185af02e909fe02c827f0cfa2a9462e427f97de07de2d789e282eb09fc4d0405980b207dc2fc8175063619e42da82d30a0a0bec51591c3128d0bee28085050ca616d435a87070fee4e2c63185630cba170c2a7840317a90b4e06a81750cb616d42fb838305f612cc02cc1f70bf205d416985010a0e49ec02c89e885a710f462e81f70bf205d418d85b50bee26043378b030c7a10946c941758bf207dc13885b5070e141428084c70bfe0b4c0ba85630fb213122b1cc630ac6330a262ca1d142a0c0c32b87dd1ce62c52169d1c70a0a0e0c20184c50cca2b4416983030fba072c5cf46658c6e319a262c961098a25622ffc5b5130a28ac4e483030fba1ed42ff81750abe25fc2a58657162917fe1c18f16898f3a0c5c04387870e131c2da809b0bee037c1bc91c50bfb16ac57244c78b6a392a1c3c5ff0b6a2fbc8e185f7070e2a520fbc5f9098e07dc33a86530cca19fc280878b0f62281c169866326be1f7406f87b50bf91ec63ca87f718c613c632e8cc30a9e13c233fc665098e16d404d85f701be0de48e2812115c919960fb85f90cca1404283927b0f2a27a2332c4c7087b16d48e185f7070e250a0fbc4c701aa07dc332843d0cfe1ec43ecccc30c7612c456847b189620b4a21ec9b113ba363c21e89ac83ef1ec4332850718b22ff44d181f7211d1ec62da89b517de2712263c5f91ed6131c3d88a2b0f2a27223d8c5b515c9131e4c085b50bfe392c51589c9130a10f621e84c716311c1e31b87068f1718dc4ee8d8f0e0f11cc5c9892e8cff0de42588ad1140e281482146658b6a470c2fb809b06f2037c33291c518362b92332c5b50bee0e1c63545ff8b6a31745f78a390bed17e606a80c88bef18b42ff85f90bee4ce21bacbef06ea44ca305d0b716ad17f630591c48b732fbc137809a8aaf2fbc3c591328a3b243c4134519a15216fc360886f0a6a115444b86ad0a7e33c228ac6b5212d139e50388fa835f155c0d744d18d82146223ac6bf11e9037623a80dc81cf10dc07344c9813229b2171d2fb05c5052632b814888c3097c5bd4433830201b2187c9cd18d105be328816e831f20ac0b740d581aa063c793830f062a40bc4eb8e7f19e10c3e0c780d506ae3c9c32d830f086614e4268830503de11842e185cd113e2ea433284e7151110ce0c780d506ae07bc21984d1037613242e185cd1252470c2da8b5f0a3a2f1a264c4c9031d134632d818f01aa3c9c18783050992173461689ab110e22d2219c18f01aa3c9c32d830f04be10cc2df82f309a2170c2e689810f921f8c58e44d1831e0354264cf2708c342a443780b305f110ce515830516522d5c58d86730c7e42dc581430fa1520c3c2e68cd71e86134415e430fa152097c2df886f0a6a115423088970fb10c1635b831119e21edc42085d1086621ba06ac18f09920c144798b2b10ee03541878539175214548e3926b146514563d88a4a861f21dc59591c314563dac2fe87b1158d0356595902f1d26194c17792bb24c2225418c80d511123c6c5c38152860b23cc264818f12120c3c1828a310a7216e2182c30523850c3e0c788f3121228ac28a8a31147a0c3c51d451591e6063c51584c912120c1428a85fd837244ca28acab70c7e14522dcd1c7144a0c3c5114515960644cc33981b915710c1664e83051b6913260c788f3099214545958949110e21dc2dc89ab0c5a2c0c33f85fd0c7a1ce43578b048b73395431e8b848a2b40bc7498653062a498413884a523020ab2264c8f3110e063c48484c91462298c1878a568993))) (q (ReplayFast.packedGroup 6 0x125c6c5871c9017093489c47fb816e179a3c7c7a5228617e48a083bb1efa02dc05680b5225e402c862840f0f1e1c9a3d2c4a10eaf0ecc2fc914119c644f405b83b5225e44ec304c6090ea309048a24609816e44bc2fc9141015a402c30486e9047e44e437887830eae1ca43d291430ea244fc9fc84d71c42377a3a8c0b7225e08fc89c8e631cca1d443f8c23b22511e9605b912f015a402c2fc9141016a431430487290f1f1bc43c1853108911d46656837319224e52394c5f92282027c1fe84010daa44fa304c0470e4e100489f83670c111c9e7a7917b21ea40e409991ec8e4b47cc89445f98bf217748a24699894a360a335c4a91b0518261cd8da307fa45ec81c45f9817e179e120912e8b233df48a08ce307763adc89d4587a18a3df46c181191aca40e22abc6b10c8e029c73786a889d71d4473b426d8a463cda109c259036e19f43ee87e70e4e48a41368212865f202c73b42b38c9a354a02acaf924f619dc02a8609023649a42de900905662e3454680550c12046c93488590d9e1cd43dc8e770b1a27ba0e7c67d17061a6202ad27b15f2182433b8055191649a45c6925b151901565c682b300aa073c4f7927b07fa2a3412c81b70c12153473b87290f7a1ce4136c6af050609b412c87550e4a4b2c0f681191c3e140c1a34055839e015417982ef171a4a04546826b0aae27bc35787350f7239dc30441cf839e015417982ef171a1824940826b0aae315427541cf839e0ace0058556839f2a34101832b05ea18242c38503171a19f48e19269036e096432b86070e421d3c0f68f33065e073417b8ed5056622ec03181ce8b0f2e340db8259040627ac5c6832b0cfa18240e191c313e6130c2c8818b1a2e1fc403181731eb2066c85c44f989f24e942c34539847a238a11bc78f046d05ae7f38fd913ae40bc1009267055a05ac0cf8cf110823c9a108c2fd042113863199306889b4dc408d81d682cb145c2e086b50c261a3c30684f50d56059429c844d011a3f0c83880bb04690d7e1af8405254a32e404144ad8862290a24ac4950739101e203919c85932bac164440785922e245758aca85932ab45c48b0883c726ec3fd8ae517622c2a0efc013004e19e4001898703be076c42581e3272208047b441e38cee004c012802723d6220452a85e70bde17742568b9d049a101a0efc013130e19dc33586750cf20094013899d0b1a077c425899713362ee45298bbd17822eec2d785c50c822e742ef87a50402238c91d887b03c6102416485f90c7213845db499b8026261c01381df1096266c63b8a7918fa316c5a4499b8cf2265c33a81d314f629fc2e283071b823dec2034997972e29740e98c00930f19d433c807124aa055a4b5c18b20611dbe13483010edd16962d985a492c30c1c59e495b85fa423c12387cc8c5f18bc3198b4692af266450b81d3129909be336826f1b550bb613b82ec92ab33c4179882e92a74c8447d494f830605cc144c289147e2cec0db8adc906f20dc9284947897e01d4928809d001e043a0b4c6470d6212940b490c29283176c90145f78cf24aec2fb49358b9e162a497c63b1605249e2f78cd2921f06e452d443d88b61af42de843d0be5242604e832082d305a469f48ff87fe393247dc3b5088d23d693a927f263203f2479ccab178a0c0461948ed82be058486148d5924e23b418088fe8423096410848b58b7e22d2464c00f19f122d66928e5900e9217e638815317a1201e36680eb10be201a452cef12225220e13a920890cf414c82783b520a11886317862090af220c4524855908208e241ac1dd0eb120be5f68baa8eb319643ac482b84ea3e1a413cb79084d1fd6336867119dd1f7e5bc8cd28fb3116c12745a785e2169a26dd2ff09b51f560dd8c3e8adb19e42b647b1811a03022abc55712c11e564c081bb0f291e6e52287df03722b023cac981037a28d23c5c64d0c6a2bf415145ff8bfe231c0dd88d48eb309d481e47079a0e34022b6c271061a15b2344c6890d220d62382c38516a119fe2db867e8daf210411a467f837a3302332d11f22420ee45f0451b8ca6146a31fc5bd16f202ac78a82568c430b2c8ea920d130206f458645ff837a23222fcc62f24b114660de85188aaf140c4ae45198c5e14621bac55706e917de138879a8bd31d6439f431f863e2de222bc08f0726115a230cf43030211822d0c00d00420e748234563815217522adcc3f130114e681f92430155146e18d8ed4851701ec14545198da220d4660447d8b4211f2278c531030511760138ffe86e3070c06a41d18b6e353a08dc11b019105160058be482370dc40a2811b0c6e11742e091e503a2051422e85c1023618dc8f283710a3213c42a7866f19860de432e87dd245218bc23587d504d2266a278c14508ba170408d863723ca17a222ec11b028a16a422e91c709e218fc4a944f18a3211748e3811b09e225520e8c63f1335046e0a281d10236146c28c4305860a3c9a28dc54f0b5e198c3f18c950362158a0e8c1d10a3214e422ec51912da254442a893683a3046c0e8845d028907460e8851906e2266c2a7863f0b5e2bfc8d5445d85de0c4455f86c10cf22a5c306873308ba1aa20e8c37103a2046a21ec5c30b45074667e89848237146421e81d118b6046a0e8c1d10a3216bc3378859230e263a21ec1d10a3216bc3378b8d1ad225b21f6c2f30b82) (q (ReplayFast.packedGroup 6 0x42bc0d581ff018e3642040c0d70dda027404f8841201602d47be802d010217e48a085f10cc2021489d913f07fa4e4a06bc0512072027404f8841201602d47be80d100ba4a7495b916f022a41fc254913d069a0d1412d405180ae014406b81a1038d035e04e809f1082402c05a8f7d005a02ec89785f9228201746f890f51f92083436f82410dd6451433080850b9644fa028c0bb225e027404f8841201602d47be805d0bf2450402780511be243d489d8fc9041a1d0c2f8408189ae034402e81912016035c86280b501763df489780dd069a44f4254907f0102466485782df04a708fc89c4081805a1c3438792b70dde3f24129808085bf0b7c02b42e3895241fa12dc66b227d03762fc914100ba03448a1850f0f461e0422540d78322402c2fc914101a2450c02b805d013a05c4298825b2272035c83f82e32276143c3d087a725261c6c65d8177207203746c142e3881e331c6fe425b81a2450c2fc91410a6205c40c8900b04b605dc0bc832d225e02dc7be8d830952144489e425b81a2450c2fc914100ba32d20c8c5f9228203448a18057013a02c4057912f218a14c412d80d722720cb40bc87130322143a06bc0d70536043c28781110779096e2fc914101a2450c05790c50a6202b402e8d8302ee3a5438d40dd87b204cc9a740d380ae189c30e86291cc6080c10380d281a317e48a080d12276037412d8f7d21821b7493f819d05c5037606e825b84b60b8e250913c84b7034489d80ad201600e42fc9141081e06743b186eb04b5037625280d1227617e48a084a1227a027c04e8d831082402c20786d481a70b8c89440d180ae17e48a080d30942129489e907f01a20ea47be93a923ba03721d4d13d016e0f64304912e81a304446fd811100ae3df408a903901a21b8206ecded05be42ba069d1390132027c06e90c510b6034a06ed139075203747be43a98bf245041b4c4a1094e44f212dc0ad0106402a02bc5912016096c02b913b0bf2450420780b7225e0174223877d0dd61c9a06ec0b701a708fc897405784b602dc8978591201617e48a08057080244fc12085cb2289015e12d80b7225e164480585f92282017402b90f5269a3d3a02bc25b01a6017404f809d0132398c73283d9008e128c252849b1e3e0da402b81d91c4a0e6c6d184b101ba12d4295814f1339096e2c8900b0bf245041d4913d01a6017404f809d0132398c732859d218a14f442d86a30afe1b5489d83d7092a44fc0ec852b09ae096a36ac5f9228223ec3bf929d033915fe89790f50afe1d0c7a7449586ce0f5c29e80531506368c0ec849507361be42528f1f01b91a8e1fe80d30b22402c2fc9141080244fc2079137227516767be85f9094e45022c8c5f92282034c1d4913d015a3df405790c5094f129476e907e87531284069c09f1cc63994069834d227a016e1e584a7093a016a1a6c09d013e17e48a091430a624314420900b075244fc2c8809d013e17e48a08531218a210480580bb225e0d3404e809f0bf2450429890c51082402c05a8f7d00ba466a1d4c5f9228214c486280bb225e027404f8841201602d47be805d069a4b0c330434d84060834103872521e9034e2fc914122860174069913d069a402c1d490c5016a02ec7be912f005a19ac89f84010b3a094c9ce466b816a3df401680bb225e17e48a0805d0b2211149ce877d1be21bac5ff8203040e1c922c8c5f92282027c1fe840f0daa44ea1d4c3a900ba14447be80b7225e08ec89485910efe1df494e86eb0cd60d1489f466b8bf245042e58f4f21ea47cc10180868b970ff420784e306ce44ea288c5f92282017404f85110efe1e8422283fd0802103c89f913b19a24e4a288c05f02e201742fc9141253a4adc8b781111b06046481c80cd033a0fde370913a87534514120912f0176431402e85f922824cac3bf877b075206442e585108753017494e83a8869b034c89e80b1225e0d343a8913f06c602c489780ad1efa17e48a0805d0b8619ac1fb913a8cd700cc47f83ff273a1dfc3be81e90eba1dc411d838b1252371a1fbc0b1225e1fc4026913f016202b42fc914107ee4b542bfcf7d1be223e487a43f786c601743b0434d8bf2450402e8e990bf2450402e844b0efe4a74058912f015a3df42fc9141013e398c11f8241227245141a683f526f60d6c1fb8c030d461c021a6c0b1225e08ec89480ad1efa17e41a6914081a717e48a091430afe44fc1b680d3201602b40588f7d225e090411d8591228a44a43bf84e3256e0d36046841b23e644ec6f8834c81a7034c37887830b21034e8a1857f227e0db404c866b1efa02dc89782410476451489484e307fa47ac7a7917b21ea40e4069819f17f119ae2bf913f0e9244bc05d866a8e930db402e82410b2245143bf84e3256e0ff47e4825317fd19ae2bf913f0bf2450402e866b0dba1b9c0c887831a5d19ae02f805d0cd515fe02e85910efe1df495b87710afe44bc05880bb016e402c7be866b8cd645ba2bfc5f9228208fc120823b22724514894857f1022135c26f8749215d164602e85f9089645022bfc2d5227501763ab83b30bf2450404f805d05aa15ec25085912056450c05b80ad016a244c897900b218a1c9c37481910a221a542ea405d8eae17e48a0809f1cc639948a287a522861e3c89d8eb700ba15fc254907f0ff61d4489780bb218a360c2988bdf2072) (ReplayFast.packedGroup 6 0x35c00e8017207200d403386dd24fe0e94003817f20fe058c03e8051024e064421c80aa8323451440587470bcd05fe00e93a923ba03f20acd1f12016035c1b3913d00a2011c037839907fa005c81c801d025641fc8bd88f50dd1035e1b38441002e40e41d98ce3008e3b1c5d18dfb096e0e6480590c502560ff48bd815920fd025e2509143076610d402880d72376135c04b914108d212c41cb4097802e40e400e8051095241fc779844302fe025a06bc3b300a20ff420a841b201605fc83f92e101ad05fe00b9039003a07120bccf7d003a44ec74f9141085a052e1ee87f8828f061c37692930296051c857414b803a37b483f812b2589051e00b9039003a0144992907f02c6236a069c42d00a2051c0698f7d07be05e423440d381a61b8c38c842d00a2052c1ee846882970074296817681a7005c81c802f00be007415d8067104a0d9c6de80d2828f005c81c801d215e031c0a58f7d005e064438b8715256e4a24033814702fe20920c8d13d02963df400b9039005e10b400e805102ee14b423483b307a2019c89d86dd24fe38da0a5d0af085a01441ef846902963b648054187802e40e41fe841722f6402a0bfc4d7236905e629681790a8643120bcc0172072007402881770e2e236c94981630281052e00b9039006a14b400e80c70a8643140bb8e270e2a080c944814706ee135c16181f107e62c9c8944141a64a41fa099c3cd027201d207ad0c11b3623fa00bc017097a052a06ec3fd0889035e2548ce281a717bc6f840d1887e02aa04dc3c52279017600e8e1b22dd005e00b84c100ba03ba00bc01700ba41aa043c1332145005e043913b00ba007426a879f0266048c8628f7d20fe00cc00b806701361b7493a932d050a033608d89d4802f021c89d8017015b00b48a0409b8066007402880670dba1b7c373927f24ea1d6c3c18de5000e0e2c1fe809b2282379c71b913c81370da49959142810f021c02e871c812f3bfc805408780ba232201cc19d0072103c2f4405d896600b48a08087096a12dc02e4087896e00b48a084972276005c241801d00a2428c7be803321821b7436f92750eb61cfc1c4913d000e12a407e907e802f01441da83bb227a005c7be405d892e44ec06f801d0816103c206900b27363df41dd88d901362432016c5dd0bde179c8a2401d803a450401690c5022201442a1818902be44e4126823f228a178c897401d805a43140888051019a007402e8186803b00740888d25005a43140ae907f02223df408a814b20710176066852d00ba44f400e8441005a431408880511cc639940bf80d119c602b404b938907fa0134222913b010e1dfa056ce651cc60144088802d218a0074066817f066e088411480ac81a321845ed92de819b00740888d25005a431402881110312057483f815f031600747be81152072161497440ad8fe244ba02ec01d0222349400e8441005a431408880511cc639947be80ad00ba40e45f992e90b82047c066836d086a0cdc0ad92ea819b4ba41a78bf280bb01747be40ad819a40e402ec11505c50076056801d20fe017489d8f7d022a40e4066c497078502b602e913b022201441bd401d8952402c01690c502ba04440668d65207200d4056810f001e1104028913d003a44fc90883b300de338a00ec02d218a05740888f89021e0094007802300a2007489c8245225208044728186803b0574087801d0686213474890bf0ca21ad423e40cd815a1d6401690c502ba0444028818706862d6c89c82ab0c1e09cc12293a3225102d606686e0815b017489d83d700a2044402e913b06f63df401690c51cc639940568df1168640e408a907f02ba06240c38e0b038502b6028811100ba44ec1bd912f088224fc67182d50ea102069a6808280bb0444028805d07660eec03a8f7c80bb402c20784470efa1bac6fe402d822201440168f7d00ba41fc0898d29207101760168f7d022201748a0806b80a20dec89d84a907c647b40cd913d273643d4897900b041a0f6a02ec02d1efa044496240579a4a402a016c17100be360c254805f02e21a648a181192072360c0668111227a00b485780ef0906125c410913b104a00cc1ae80eb0d9a0124805835f0ebe103c89f83fd07e64502016c05f02e2015c08c90391b060334088805102c63e24155805d005a402a02ec07901ea0694566938517ad00b689e80cd005a017489f86e1010244ec1a284051de901760b180cd00a21b84040913b1c6e1d8c3758dfd11b6450202bc05f02e21a6408c90391b0603340888057201601ac14d827100ba3b048574087a53a38da02ec14100b9020606686e100be12a4412406b80ae402c02f81710d32046481c8d83019a04446b68f8900bb0fdc8579139005a450c1af913f048a44a411f824d225e17648a2405780be05c408c90390092360c066811101d5014604c809d00ae187402890c50102402c0568f7d00ba044408c858720720124403405d8102402c0568f7d016244bc068914300a243142fc914100ba08ec8948087043a37c403583cf0dcd021e040900b016244bc02b81ab03fe0b74129408181a2450c02890c50bf24504298805d010211143be87810dd61c640bc81770106044401b802d21ea3df437e912f04aa021a040c5f92282103c394913a80a3015c04f809d108202ec805912f00a240e406b870d0102080c10380d32252))))) (q (q (q (ReplayFast.packedGroup 6 0x49e2e180550c2a0b9c17b81270f9a078c1ba910b0b6e2c42093cb8f0446101c0168a10824b13bc00c41078b7a19dc083869305b64c9a083c5bd0c26307c2798107024a109a083c61309e6307c083812588b2113c22f8fbd091e184431a85950942422a083c61301ae13cc2de82570842027c058808b0b7a17cc31b81fb004e0e742c780e98a46175206bc5bd0cee0bc40d480d7184203a434984850076041c11c8231011a123c07c410781ae16f4178867701d21a4c2428c210352041c10e8826820f00ec30a82f1090a16f411a85bb011a20fc07ccb790be503d6150854481d3035c35986bd014203a41788c21011a3b4405540d783520bc42de867709de0fbc07a80d701f21a4a06bc2f10c2a00ec33391e710a2023422f80d681f30fbc0d4807d01f2149442140f981ea0fc40d484ef00fa0bc42de80f923ee00a4469808f19a614945bc40f985e208e462f808f03f200a207ac1a907de13bc03e82f10b7a09e433391e710a2210c0468e41047103a61788c210b7a209a06bc2f10b7a08d411c8cd303f2234a069c1b1125102b625a8e2481370c6c13884e8812f1acc2de85f3063e4e2a048c1d3000d01ae7d581e722d5015e7d28faa80a30bf43e6403d84be16fc179831513ae40bc3298cf102c205ac36b402f91ae237c0db88d0805b15842ad401d98c205ba00bc9111516074c5e4400780ae3df4003913b002e0eec0564017802e40e402b8f7d005e007406b91dd0dc63cfa003c0571efa00bc01e90c5000e44fc02882d5228a00b48a080d70df6093412386eb048244e4894912f0686099410182190cc2402a02bc02f007a43140288132805f015c89e803d218a001c89f80172072007404d806b23923df4671802f012d01ae04d9141007a431402b852d012204940354091813645047be8ce30121026e01e90c50a8600f4862805702ba01440938188812300f48628007227e005c81c801d005e03d4033913b0dce1e0c22283fd08023bb480540578136015c83f8007227e44f4048834501a61bec3b893f909ae03a48a184df215e00f4862815b076635c40a940e9a27a001c89f836320fe015c04883ab01a61bec3b893f909ae15a401e90c500a2058407c848f225203a407e9139020e42bc0a981f5001e00941778550820f005c81c801d058e0c2207ec43f1bb503e689e8007227e0d8c83f805701220eac06986fb0ee20fac2e3914481d300f4862816100a24e3a06ec2e10401034e83f8017207200749924091802e40e400e8090813741fc89e8007227e005c81c801d013602441a2409b802e40e402b907f018a001c89f913d06c6007467185dd228a03f437d87030ee21da41f585c7075502463b391dd2649015e02b80ac810314fc785405787fa001c89f803d218a10041ff900b1dda44ea01ec051005a02048058091227600f41fe8efe807b00b4040900b012244ec04d907f007a015c16a91450482091c89785412251015e02b802d0102402c89e80d319c604ac9cd40d3800e4af489f403d805a00f48a085310efe112204dc017207200f401691410a621124083877e8123015c0168081201600f48a08531000e44fc00e80f501f1015e01e802d228214c4003913f003a015c89e8091227603d41e68f7c8123026c02bc3b3005a0204805803d228214c4003913f00a20d8c048913b074a4a7402b4091800e44fc1b1803d005a450429883ff088a0efc3bf40578efe015a02eccb907d1015e06e8efe807b450c2508057007a00b40408ce31e6a402a01ed143094244f4003913f002e00f481c4057894244f4003913f002e40e41d9803d894a0d140a1907e800f024402e900b00ae431400b90390102001c89d803d003a034c1fe81471efa209474d409180ae431402e900b002e40e4040842d003a01441e384a901ae41fc37d8bdf0dd614b40c3846880bb017420b914100ae431404891430a620ff407481548123050403e8051015605b489c9107047e44bc10c809103f5050602e84172282015c862801d086e450c0a0853102ed050e8ef8cba80bb01748a08007227600744308f7d218203a436e414181d21c4a02ec057218a001c89d80172072007402880d3078e46ec6f391c5097a14749b8405780ba402c02b842d082e052a02bd141000e44ec00e80e90dba43047be813900ad03a6003913b24fe49d40ce80d72279015e02b805d81d2017404040e99efa005c81c8007227600f400e80e9104a3a6c1fe817881d3020400b9039000e44ec01e8f0f07fa0504041405d82724b12003c05d000e402a04bc14300cd02068a08017207200d404b80e9227a020489d8ba31bf6001c862812b227e41fc2008cbb1dce020a074c017207200d400e83cd095241fc06b80c50df61bac37a8dfd010603a489d83fd0906011c6e74081881e0ed40404097a282005c81c8035003a3df474f913b012e3a6c2008007227d025e8a0801d1efa3a7c89d8ce3012e44fc95381418dda4a4c06bc01720720074254814080bb0144561400787ae0d9c00b9039003a001c04b84a920fe4c9437d91dd0dd61b8c8b78f7d008e37ec25b857122f5001e0039141085a105406987f92189001e0038f7d02b212dc6fd400781ae44f400b9039006a00749d480670e1e1b7436f927f0dd60e94003817f20fe12948a1805d218a058c857938d0106135c1fe828080bb14c402e4163a27a) (q (ReplayFast.packedGroup 6 0x229a0f8c02f1a3d078e59a809680730ed401c412b8256251a094c619025107166fd8d84835314040d441af897e0762040c0bd01010116022843a8357343c26a41298c2204a20d4c5b11881067672081528323097c79383571e6a36ea0c7c13b19e1063657a88b4830f1c2c4f5417f8b624d420bcc9810cde3de20a2c6b30cea05120bbccbd1edd05be495828f1f3505ae056801a82cb01347b141518cd2414a0a3c1bb04b2181c51340db870616d40dd93ff0d9d022691486ce804b145c79b84bd011200948388b6f26b2114428b86b51b66205a044c51709721d4a012c5170d6a00946d984b90db10096751815f004a145c19080191a3900969ac8089004a06144704025a0e202243798517004a027478e80db103900960448025028d022605485170de638ac36140258a2e1bcc9ac86b5011205ac0b284f3004a02a4216843902a241c43568023001e3b7c1a182011c8208ba012d359004a059637981650bf5009628b86b50de602240b584f305e60fd401281510c1e027462884d082d7186c2408d4b0d55022617985170d6a022427b818f08fe1394271413382662b520b1c6b7278105668a792530461036e18780da829f19f4539414d943627fc1f389e48297247c4984147920e3a8a00bca17002e001a0a0c2711235049e4c085c5172904960f98210820b3e3c8aa81e921fd035e8b5911d03d23eaa056c1b100b1028606b80ad0d16049c0a0801104e22f440928127002202b434580d7028209c463886bd0d66028408285bd16f210820a1c6591f7d050605680d70d7a041435980a10b7a049c0a381410bd6095a0a0c0ad0d7a1acc093801300221ae435f80c9171e035c34581431dca015400c850b1d162f4413382230da21dd490387ff080e09f40a08a1f1e7a2cfa0a3c09d01161f7a0a1c0ad020a471409380490bd6334a093c10501ae16f40938214820b02b435e86b3014204141ca838f01ae1a2c1c8814304ee1ae43438bad0b29050e0118b62824f02b435e86b30d7e1a2c34380d70295041605685eb0b7a049c213804d0286041481141439d92049e05685db024e0e8c35e80d70d661afc35c868b0d0e19dc1f8814b00220e4c2ca80191d160dcc5e8861d0c4e162c14c869c824f02b435e805506f2035c35f86b90d1616f42f685eb028600440098053009a109c00c8e8b17a209c406481270572101c58789c304b244120a1c14300323b240a1c143015a17ac2f680d70d7a1acc35f86b90b7a0534082c0ad0d661af434580d70d0e1afc0a38c210cee17ac2de8257013e04140a784790bb61ae40138365071a0dac2ca8fe10bee1eba0a6c68b0d0e051c610867704ae027c082814f08f2015405082770052237475b814d0aa220240cf93050c4a19640648a1714de2ad451b8ab11526296c1809012829b095c33b8d090cb20f5c5354143815a17ac06b86bd0d66028435f868b0d0e16f496f8427028600620a5c019028f02840a1c4790a4a0fc47458277154e31ea056c0ad01ae070a083c1d3020d05060648998824f03244a6410783c2001a056c6770b7a041c0a183f100323a2c1b98127204e02b40a082711d5e0a848b880f4828300641b9814d024e050432481e0828316348934123911a28ec51181bd14ad02b606b86f7015903a61be8aaf161606dc5c540b5824602d2056c1470282035c0a587df07ae19dc2de810701ae050c1f783f100323a2c1b98127028e03a4757814102961f7c0568acd08be09c481387ef0b2a195c64882990be6152c75e8d571a7205640b184a50911058e16084b700aa2bc45728cc11421056614283fd0a5a368c0ac829505820dbc088802b02c63fc4853902d1dd241920b1c1630106401c1258ffc82c71bb437892930f061cc4224907a82b342ec8008f6f206a04641a340ad84e219dc2c9864d045616342ac8011015903a60a380d702962de4074414d81920552074c5bd020e050c00c83f11d16049c81383ef029a03240aa858d01d105366b7814c82ab260c50d8a111332316c4a6414d8b7a17cc083814300320fc47458127204e035c0a68d0904c905362de8107028600641f88e8b024e409c1d39111048a43fa0a0c14300320504252814c8283050c20b85bd020e00641f88e8b024e0fbc06b814b04e23abc18d8acd0282022c05881af0cae166c2b985f2829b035c2de8107028600641f88e8b024e409c6cc80d70b7a041c96f8143082e051c00c83f11d16049c813814b0be6357c176808b009205345b0818c829b0e9c6738df11b4a04fc46541478286149400c414381ae041c0a5814302aa117c0a68147095a13da0a5c5bd029505565bc8142805f17fc0174143970e16f421380d7020e095c05885f3028615f40aa84f3274a13220aac5bd084e1084026810701ae095c05885f3028615f427c814f0af219dc27681550d261bdc71a823d1c59055634782d91031052e00693491a69051e0a68ea7183d050e2de842704ae050605890328267243c5f541278d1e18548f34107824e1a3c083801906e6035c33b8133096607ec7f093028267041c00c8525024e1a3c083801906e6035c1f883ef00f619dc0fd8011260604cc3508fea826702ac5bc85bd0265049e08381251b2a19dc38f85bd020e035c092869300320fbc64583f107ca2d8430a8bd1002201ec3338b7910a216f42858127026717cc058902319a5) (ReplayFast.packedGroup 6 0x12425884b7057e062c0a59031019a3fdc00290e1034a438c10b8363006a3854101848309ce00e486f80dd21ca100404286ed253a0eac06485e11a42333206ec2bf031630f4391810f1b4a037201cc0391fed085e0a582bf0316120c8ad90df0073101401c90e5187a0c9c86e88f3023627920d2c043096612c40d284b70296062c15f80cd000a43847fb84830502437c01c8be321c906961f284b1096e052c15f818b1a2a471410b83791b922204469804700b236944ea8845124a24542da8410800b12c425b818b009212cc0218203095212848a880051bce02fc0c9cd0921ae08fc86e4005a1c641b481880c51fee00d400290e5080202143769293264a04040c98d811d19064e18582ff1875001681890e521ce3fdc855800521c5033643080490966010c06680df17e630940d284b7092e12c40a58a9d139e046c0c941a580860692066c043019a069625b82be819b12c402484b3008612dc430818b034a052c10c80cd139d086654e8c2f0166379a0d2c18b10c201dc8ad8dc91f2a013477f8029013a34241b2810f1b4a22cc7238f5b11aa0bb48a3822f1d09064e4598c31190631d45df876f1699052e176811b18d9012625a8048819f24cc1184049808611c432886750016012406486b717ca12dc31b82bd019d05160058b75062214a42938abf04ba24640c08162809312dc02182bd009104762a8840305d1012633a800b00921adc5f2865108e218dc067c3531af216fc12f882f1e85012625886510966010c0058471057e062c0248f89029605142df86b3023a46cc06783f921f203720b2c6371949052e007811d801616fc35991b3183a240a024c4b105da062c02182bf0ca211c46ca811d02960034008800b009e01247b18193029b002c2df8fb30611052e44c83f9029a438a08ec63708e2365425880430ca212cc0058ca505da062c15f83f901ba438c4859251277a2a7a085d30d047103ae021811a81bb0afc0c580c902960bb487140178572005a037c5bf04be2552021c4b3002b005402140458cea19e4022887c802b0054238879708e218dc03786591bde0052037c015096e01bc07584b101b903ae30f8659013e4b0443e89350526055a06ec6770cea19640ab8b7d1fea2cbc57a81a480df00540ab867723d6000c25b8af510fa0a4c589884b272208747b44015896e12cc00a84b5001611c403786830932037407582391d7a3c1a075c0dd27363c1a06ec68304be08c411c92732736032e29c884a80df16fc02180eb1e8a15dc0058015096a19640378ab3046202c412f80dd01960bdc7df40dd801617b45f240cb9e1a12c402c8eff0bc221a48e2883b05da34ec3ce8c4f18622f4c61c406f8016047402180eb1e8a15dc23886370f264a3425a80151e1a12c403789230196226410c902902160bdc73d80dd063623f42d5805909ce178417686308217196415682a5021a1b9419040cb8a96010c0058015096212d432c8239009a023c8e2805909ce20ec06581411b4d032e2f08f0d05ee39ec1768d3b065e342c3f6406f8cb2042c41580dd0559010e25a8594802b16fc00a80110016012411c889b061d005600a806f0086196423880eb0c6e3d1491985770ab1010e021865901d60ab400a8f4521b2002c31b83410d2501be07580151e8a010c0058637004e1554349806f21b21964075816480df00540758f450aaa009c0ee40158086002c037849709620a143b9891d0d9200fc00a835b25e610243f980cb0df61b1c0ca8197109649cc43d401590fa19dc33a868108e2005413991cf02ae0a4c5be80fd27221d92139c87d0cee196423884af175e47ac0ab92b505264e44471401590fa19dc32c8273095e47ac00a42738cee187c32c84a102ae0a4c6ef858a8087362402141a590fa4b340ab41758cca2f841dd888a808712c4086800b023a12d40ba81a5148e004402480431e1a40a411c93a10b4e225443f82f7052a16ac3c380590bc2139c1768d3b043e30c20bac4a5083e3f8a0b2c1dd06820ab200ac1570526212c54d80150a7103ae0ba816504ea09cc13880ea82eb09cc23881750f2e071a190ccf1058105d6138816504e6002c23884990b7e05d210fca9d079230ba075c321096e03ac7e3416582ca09cc13a832d00ee00a422e838f04e2002c10f8092865f273c62b8cff1952133c422432d801605941398271038e3d8a0b2c27304e2002c02981648643002c23885c1011e22640279028863f12dc0c5430f8c6e3a22184c843047101be9cd8e5900dd0bb650488c284ef09dc4bd42eb894a0ab20b0c02f26e208940dc81f881a3058406841a18342067c17591f685c73bec95042e18a06294216fc397073a013436942dd915a263c071896c85b7097c0e142d99a4a35cc11c42c78c6a382a161c67d00350aee56f89a685571ad428f8b690a290a860f49114853732dc6d442998bbe155a147c6cd076109de68f89a684b72b4c08d8ad484af418c4c042558a9a19fa129c4b500a908de2a686cf03764cf203fc59700fd08be2c188bd06061f6c45087b520c606c42a7855f06f219bc02c863b0a5a22ac11b862d0eea13f411788ae846f13846508054845f028445c422b84b206e4197422989d62c7a110c1bb0506224c11b8736824b16cc09242158b5e24ba108c5b50a0a359a0fcc94301c624da0fad37107060e144ec41f39be2))) (q (ReplayFast.packedGroup 6 0x1dd42d785b515e2278c4c0894b03764fbc13e89ad04ce0c6c05082f11071078e05386630fb61f740bc810f00aa18b44f68a0f141a280c4be866f0aa618f4881877526e22bb46a1897d13f211b466589a905e21f5a0bcc10f00aa00f431680a70cc61f743f3875502f226f450788490cde1dd48b984250b9a078a0bcc6630fba043c02a862d02f20974087805513e21f544a1425d8cc61f743c487b50b1e07646378f4704da27f210cc67b0cde197c4c0421380aa2b920fcc4ff12ce471c40a410f814e043c5b7865120fa07de22d935d0b7a009485888411936349a0a7c96706461dd2087c14f021e060608d897c821f00940a7896700b206c408786630fba34145808162829f053c68280a6829f01640d88025030243340a7418180b206c408788770cbd058e31687750cbe0c8a0a7c4d31a3e2772087c0a7007a043c24292b103ed043e2df80a70ca241f45b78025108602ac29a810f1d46173433187dd004a18b418d8121029e1dd402c81b10cc61f743da816304ae182a0b1c0590362198c3ee92290611029e01e80c8810302040c0865106224aa435b873301a21aa2040c08106221edc35b8651023a24b41a981630609020604086470cd20d4a040c0a70b26128404081d9042622440fc81408427164c0ec80a70102128415a84cd027232fa053c0a7205e1ff43b6821311da2222109c0a721860cfc2ee858d013e164c0d784b5072e2aec10984a1076240bc94f41f9896a0e5a0cec1f9114d05167d985dd0659033621c832e812f47f433140859f6e14da01ec219019a0c7c34a80850766025c338862d028a198c01e87dd245209dc27e82de828b097418f8145019a1a5404283b3012e046c61683350236196c226865d0fba48a43c48bf503390cd6259808485bf2bc43ba4277830609da12ec4c10109086625c8084833b4d545b241458b1e0212066c11d16ea149c18892a90a52097417786b706aa0c7c3288919015e38bc0668219028a0d4c32d8163833a3e2a076ca8305bd033635b8311110a058c06688b0810b03b419a8337084a0c443fe85cd0c9e01641b8928305e616fc12f886f1796021219bc33501da109418887fd0b9a193c35b85d306590cd659580ec865f19d466783fa865b1adc3548475112d0c7e291831e864301640d88804863f365479b8e5d1d82194423c84af07962272187d29b1a3e2e62184cd1f135a16c44d042e98572032417442ff84c2486a174c957000d0b865d5820101270044049810a831f063c2c2413b82760af2169cf351e4d063e0c782bc859745342ea42c38ce2398210fc1bd043d02262a6864501121cf43df9217186e15ba15dc52911ee3fca152c2691831005e064801683e322ac0f888ae84eb028413a40458c46011471e411d85de2dd43bb83111cba14a40a98cd902390a6e6d2813f11850a363c8883f00b90a064678f4284e729dc1c18704843f16dc2b0416b897612d40b540918cd20242109c6b10c8e19d431a829a841716dc0de92f683332a8479b416b8d2a025c4fb89fd05c227a20a0c669157502b61658980812f280404b80ac819b1edc0b140ad9396164c4ff4097812e02b44fc811b0ca60c5459580cd05e6097c01e81410b7e2d12066c0cd098a2b0451687d515f502b625c81d8812f084c04b81d902d62dc40b58c15015a38ca0b5c16b164a0b4c603416b8ce60664478816a83332d4c2da81990fee2724581419996a616d41058b030b1e066204bc21303b216f422c821f10da2cdc5b88b250b1e09cc5b9922f0fba1f9c3aa89810b46170c19a8096843f0a0460a858f182e18f410f822e850309ac4fc89450b1e06ec53a89fa84e7046c5ec858f19d20a3454c421384e60a041fe80c906361094109879b1a0a033456082c3238e30fc57d421396e22bdc6228ce919d6311c54c863d0b6648bc1098b02850309cc13ac1c300b109ce32d81d901920bc426582710636194c2c793091f7d08be32e87dd2452347c4d2421f8376298210ec19d112908663e5805883ab22440ea4209843208241068e80843338c41038e34842f042c2ba41d59a4a0bcc96b8af50d1208e20d2c1a51d72222471741a584c610ca0c9c17313d5052e2188de880b710bc02d411da4ba054c007811c821f119c2df808d26e9038626188aa819b03840668f1081c30c0c3ee87b5012a080c37b8256819b471c06685b701ba180c1018055145618dc05082f519490376538838712f1033608d91c71d26170c4c086630fba072c642892b03de49844b740878c6e1352042c31704be16fc466405d8b7a4c02027ceb3193e038201ac2bb12f5001600284b1063d001602182b9000a010c25884b70295001600280cd009212cc0218e1100ba12c402789cf124200d408d85b518fd013e2598af3096201f47fb80490086002c1018085085a11a405c821f0b7e30bc085823906da013c7208028810b0214872405d819a3fdc00280490966010c10190e300ba43942008035010b021487083db21be12dc5a14085810a2a7425b80870336064a042c36515dd017670b800b0c6e378201cc00b165900d64e7811b18c9001606680490966010c0058471040612c425b818b057e052c70a90311c223fdc01a800521c206948718363042e00e426b8d1522c24714610805d21ca1c8c1938da50192178486e88d510d2075202ec40100ba021201cc0430966) (q (ReplayFast.packedGroup 6 0x3aec91182471cbe3a04091c5812611042e00f81099d5217741208ef681ef0f7401940bb8066007c75085dd04823b4a029c0330077007c6a285dd0482358a019c0331a9200cc07b8d2b0c6a04b415e8295052e35341248d3c806703dc00f86870d1a17cc31b81090176048c01983b307720eec08588c905aa076475692cd007500ce0a383cb028e007c1eb80531d8a3b0c750835d0066239c0f481e71c721d340034053803e18d415e8295052e014c754823f1dad014e00f805300660d74473817b003e399c0f38ea482f7007c124823f1cbd048e31a8ecb057a0a5414b8ee1049239d208bc23d1ce902ee00f86870d1a17cc07b8109098212a409680ba821712a407f41098c1a184c6ee909d1b62051c16a83bb1bad03fe7758eef07723542020c01f1d6a35140208eb081ef03dc00f86870d1a17cc30686350c2642746d8857b0b29035606a80ff1a6e079c71640ff83d21bfa06ac01f1a8a38d40f28e5e817707640a34071803e08246be8d75040a35ea033c01f00a73ab401dc23f1db500c60188d51007e34da01bc053003e1a3c31b868d038611740e3839f083a042a018c0330062390a00fc0710c2200ec00f84a90bbe422a00fc03b003e00dc038860d0c2a0aa419e91f48077007c01b80710c2a15f401d811100ce048c0cd80bb067a035407f8e29049a386207fc1110c6e046408b80ef1b2d0356088819b0c6e34ac69980ef0db502ee05d8dd080cf007c01b829700ce0b6c71c4067803e00dc038857d1d2606c412f82188077007c0e6803704a218d401d810900ce03fa01dc01f006e00ec0bd81b701aa35220dbc6351d7a0f8c12f8f35080e249c1b8417b803e073401b82510c6a03fc15784c11c72312c6a4403b8c2a00dc00f8123039a094431a805f007603fc157813f262a38e207fc8c3114e0b14331403b8c2a00dc00f8123007603fa091c34b068646f207fc01f006e0354709403b803e00dc01d8dd101ab0abc033c25f005d00ee01880710b0236c4285801f006e15f474982850656185431a863701fe4a4c8ee87170dc605ec033852d0766097c26a840701d240445bf401f806e01c401d82630386007c17c858f0bde035419e81230dee38fc1248e2c824700dc19e8147038601c430a86350c6e453c0ed8b070b02118c0088027073a05d46728407024603a4183811b15ae298c0db8b2881ab01c42c781470bde177c01b8263003e0be401d81c30c22183431a8e391da63b2c20380e906061f7491480d50b163b1458383b91a91035601b803b038618d471c840701aa098c17c80e900e20ebc2508ecf0d2e3afc1a188711c261e44298827680f723bc08d8904806f00dc01d807a826b0794003407b94d218d415c8637038638e420382890246043c19380e906023afa01bca69050a00ec7c68f911b32070c9078fc51b1a01ec0888109097a13040a381351a4634dc6958d5d006e060c221932f010504d601d8f91241e3f147c68d8d00f604240f881c3050a094431a8637026a380c2038289021e3eec07441358982051c0e18d991f2218dc37b8e4f1aea370c1dd932d1c861bec09a83970dd636841fe917a83e3070c05fc6f71c7101ee0e1863505824cdc3848e13051201ec01740bb9a92045c709407180e218d41f18594810b101c6d04071810a01c431a803b03861c2499b82c1005e0a2413280bb017e384c03dc11702e637440c184a5200501c601d86150c6a098c0e18071007a0be4203807b1ff6215c71840718c6a021401d81c30c6e01c446184071a6e38e49788e0302324cfa038c03b00e2070c0f88e2d0bbe092c72b41f1807601c404281f101d201c41228237000d091601d80710c1a185431a92f1067a0ab411b8e070bde165425284b91cea13c473c4237849618120f8c635038618dc15e8d491c72001c2038123005e079408d8a8f17362922078c0f1028d076676580f187723b12042c63509821652038c03b00e2493431b81e103ba4c240088023016e130407880851a6e3524017829725e234ac36d8d32810b12e4260803b0c6e076408786630fba48a42ef81f104320f2c0424219852e0a7c2528e391da63afc767869701d102166d8850b010907c631b810f0c2a1a3c93082e504ea0e82042c63700aa09dc0f88085022e04646cb41d9807618d420388c30e1238e46d08119022a0d2c14b8dbe816f18d42ca407183ba02dc0088071098247ba0a3c2190b1a27440a381d90c82274c2e289cf0c5e16bc44f8245138108ae2b4810683b3273c0ec8b4f0c6632040a387990b5e1cac3dc8f85127d051e49d8973028e267c4e7826b127e19f47c281bb10b9051e0a382190c6a1ae43e38958828f08dc4b989cf127e39dc3de87391e46267c10c89cf1cee1ef439c86af04ce06e4141826d2636262c4d98229028e293411582f70232073415988b2846f24fc4e7867d04da086473b8237091a1ecc39d896116624c6c591426d92e6273c136868304321a4464589c684db09b449f85ad0f32359a136c3fd043212d4198425d896a12ec02a4219939e275431687990cc64c2c10c87eb0da108664ea897324b624fa0fac0ef222607d481a41e393e208640ec81e300aa0e144c0894b20aa088210cc10f0b26286a0f1c10f143505e60dd8b411acd043e08781e300aa05e4337821915b626020bcc10f03c6029c33187dd245205e402a862d0ca2) (ReplayFast.packedGroup 6 0x18c10f821120b6257c4ed822d031900ee01d804680cb130c0234053808226e2023c9ff008e269402089790052019433e805280cb16ac33187dd16ee1dd44fc85af13f9011e4bc826b01ca42044ff404180ca27dc0348041008e27fc01e8a0100ce17f425881f880d325e4020804713fe00f45008afb012a33aa020c0710d8201a402080798002394a020c04100d201c43608895008e27fc02c8f5102b60872034c04713fe00f4500806900e2011c4ff86630fba097c5b88079087a260203cc04713fe00f44e48b530b6a17f2038c06513ed01a631d80e5045d01964bc852d008e27fc01e8a01008201942fe80550086131404a8b4a80cf19f433682151769019633e804713fe00f4500866d13fa08544fc405393f2470c2634047898612d4077897900820ac42c981471172011c0268f2b00c62512026cf3515ea3c9c59c404781c627a2020c04113fe046c4fc40418976130c25a8055117225e42c98147132227a41348493070a27e201dc16b13f100de437825f00e6238a019c1b91f2500c66398cab20c632ca014c001021e1acc064831b09b209c43298425063200a402c8031050e211c0248d1b013500c600087c7100100a600086530636136418c92b1195e22242e8842504e21acc33c85bd0142121c5bc824f20de022c780838f00024ac41388287108e026c0d68028803f046c4ca4017850a0322000c001002e02e41f08bf7000201d479a813d0d1a007c3478239017d005e00b801f0d0e1a342f940178062000400b813d006e005c000801f0d1e18d431b868d15ea4e6c11c81d70066021201bc017000200c409e80010d1a2bd414880588067000431b813101dd005e00b803187c6000200bc017000218d431b868d028e021c2ee8ecb00623b1416a857b1d8640ac250842102723b3c64385311c2500c6765814700620ed47614031800218dc3468047072e0e741b38f35084d005e2ee80010d0e0f8c00b8ec5101a1284009928f0a91005e00f800107c6051c7508ecb0c6e1a341da8ec319c22e8c023839d20060d9c2138873047e3afa000c033003e1a1c34680530002005c019858f01f9005e00f80171d4a010411e8e66802f185434780410002007c3068687002e00c41aa835105d6000400f8635057a48b46bb40318082007c30a863502860ae411f8ea0802f183402080010c2a0bac30a80170d1e0b9c00f86870c6a01341aa813b06a1005e00b800109de10dc0b380791e9202aa00bc03700ca00cc0338041002e035401883b300d21b9c3c1803a80cb00cc000807908ca052a00bc03300ca019c000816707ba4b74000801f0d0e1a342f9848f0182000401984a5003e1a1c34685f3087e4b74214819f0c1a01042c786150c6a03f42ea8201055a020400b403780ca01040f780330b1e000400f86870c6e1a3401b837907a617cc2e1843f0baa043c03880d508ba4b74213921880e318d45588ca7155900de01986350082163c6ac80010c6e1a346a8803701aa4d8c6b1843f0bba17542108d5d021e0ffc5454037806600dc6aa92dd0386348c1018ee3080a254c1ee8d5c80cf0f5c0194065806601042c7800100ca03f4033823d047e399a033c041003e3a041218e5e80cb00cc00f86870d1a014e1ee85f2809b18d403d404180660f7401980010a16007c34786870d1a17cc2c7874d0b864c2411880411c6a08ec71840418c6a18dc203810f083203a201dc01f00763aa411e8e6a807700cc1d98041047a39c40978e74806700cc01b8d55028e01346a883b500763572026c0b70066013431b8397003e3514343868d083a17cc2be823d1a79013631b80331546007c6a2868f0d1a08e411e823b1a7a20246a0403789420002019c0010942051c000850b0c6a18dc019803707760edc6478efd0a76015404b8c86806f051c31b8397006d00ce0a3801f006601341dd83b71dfa3ab42ee817a809b051c01bc01f021203fa019c3fd0002007c31a863700663ab4026853b083a13546c38111006e3924101820d1baa391201bc01f1d5a07a401b8e44809b007c75686370d1a168434385f300a60194213804d073a009c396823d1cd9019631b8efd003e1a1c34685f3000207f407891cd00c9014e00f86870d1a17cc31b85a1000214f40298ef903fa0196060883f00cd014e000853d1c3a14b477e801f0d1a3ab431b88c907fa142c1f284491ba61dfc3be835b25261dc411f83e91db6135c0b68153094a1c746fb8dd91e9637b2019c6370d1a16840a38001003e1a1c1dc803308b614f402e80531ba6009c00f8eb5000208fc770883f04761ec40fd8e9680a7388c00f8eb5000218dc1b381fd19be2a0c0608db71c9e20fc08c83ad1dc100ce01981470772007c75a86870d1a17cc05b857d022d00ce22f80010c6e1a342d08919000210c430a868f00660284333852a806710740008431028e0ee4285803316fa18dc02a801f0d1e18d434680370472499c081840703063c4c0744033882a18dc464861322c1000607b8637021602ec309860d0c6a00cc1cb845b03560d94541841d082a0f046a38011003e1a3c07688c909e61854407885f03fe01c40298ad909aa044425483fd0246019472486dd1ad620cc00041238b020352085c03301ee014c0858147076e04b42ee8147076e048c0bdc2411e05048e11e8241047639f40918e9c825b007c75685dd003e)))) (q (q (ReplayFast.packedGroup 6 0x6e13d8064802f008c41a40098012005c0148a13141e2bc45f7801b003e12c45a5401f88e20c0c3ed91a30fba072c00481cf141a19544008059014226a44be86f70149006e01480090036122c0148017003600c40048bfb102a284c33b851316c211e41818a0f0fba1f6c0e591a3039e116c2de84bd097203dc0508791141a051c00f82911fc60bd404b83491b5e052408b403180aa0024245401b802e00244b185b3141d005e01480170012284a00bc0170012283a00bc0390012006c25c80168037002c01e803900a2097c42784b90b7e03dc00d818d006201641ab8f27016e116c7f3808f19ee00da028c5bf007203dc01e8031001226a402c845b0d7a002409d89bc806306c435e83030fc648d4014801b006202dc00181ed04a201742e18a0b0f9900c618187dd0f6a0024300803102c500f605f80398012280c18187e30f82006c0048039002e2654480916c80730c0c3ed91a32616002401c9173007a26a41788271014200ec03f8f4c807b0c0c3ed91a30fba367c004803d137a014417e8f530b323db4167850b159200ea01ec3030fba367c914800912fa029456f81b106ae07bc70282f70b0a0abc02193708073002401c89a917de00249278b4b19ea310c4de403980122fbc44380a1169500c6004860b0062029450c8c228053029c329810f007a19d4014807316de031c02c80390385031e83e802501aa4d743ec82f5011a02aa039c03d005201cc33187dd2452043c024827680e7043c02480a70cc64c2c329862d00e600ec161803d027221da039c10f007a200402c82750261006e4a480098236053c03986630fba1ed400d81b120c6002464687110cc61f74004862d0b6a37d40b540738036198c3ee87b50362052c831800913c5006e02c80098c5a198c3ee878900e6051c004801b01d6043c050803b18de031c2d789f0818f214c66d87748037046c0b9804302e6002405f80548013046c0b980430012060433187dd0f6a01cc0a38f47134500260c086630fba060c33e817301ba006c3da90c906f201cc0a38f47036a06fc1bf81650cee135c6cf922907fa2b7c06f91c5021e015409689b700122b7c063901713e9002602a852d0a1200220c1c27f0303037433187dd245226b456d8d1e82cb03ac33187dd245203740b28d1f03761e240398147007631bc0878a950cc61f7406e81652452060468f81bb024208544a5418181ba198c3ee922902ca347c0dd80eb118905960b9811b0086198c3ee878900e6051c01d8c6f0242043c6088c130b5e492c497414f808605ca075c0eb02e501ce26084b301ba198c3ee87b50fc605cc32d814f08ae02fc03982c102ca432421e837923de06040bdc87d016d059691492ff20422b7c0dd8a6480e7115c22c84b301de1704096825f10260fb403984da829f1164259810f01ba046c33187dd24521f8c0b985c1029e097c40983ed0b1e39a42b192ff0312408456f8cf103760c34532414f8966196c087805501ba0b042dc818b01de16bc63c92ff206104ee33187e70eaa4b8c664805081bb046c33187dd0f6a1f8c0b985c11302095c86481b106f205ec0c180dd04be0bfc3e485c31026113c038831302ad03760c180dd02ca043a06ec14f12f6198c3ee87b504ae26042d780dd014204ea0a7c183023626042d781730b8203dc05f814e8307002c0b94181998a089c21e413b92e20c9409d417b82e61704823414f8cc61f743168043029d05ce9da849082db10ac96f8aba82d731743ba414b8b6a3aaa0a1c15f109a215209ed225130504ee57f8984827300a4098c2f501a904be2de86bf00cd04b62e08078824705840fa4117838603bc0bb81612805042e0e081f2819b0e0c0d440018002033202dc00100b5033e00080ce821300046ce40f5800203d2081c001128103fe000888281fb00042a240f78002372a078c0011b7103960008d7881ab000465240c9800212aa060c0010a8d02fe0008c668177000488740b980020f5205bc001152d026e0008dcc812f000419d40958002383a043c001224d02160008e2480f7000481d40798002478a038c0011bc101a600081a280cf00043494065800218aa029c0110026156200fc11b002f007c00b8994803f060400f8053023600f403487dd24524dc4833899480a712c408d89950236014c01d8a03007a046c03487db2346284c185906880a7007c02980650142019a034c3030e89019e08d803d1426019c3ed830280cf26a44ca82cd14250196239805919aa0bea00fc4b7003e019c029806515e200f408d80a1070226a450987e10b86141c10940678236265401e811b030212dc40a87f500a62bc416b406586e2014e0c0805302360c82029c0530236280c01e811b14260c0c3f287ad0fb6468c2e082f3132a01944c4803a80cb000433b915c80a7046c01e8a130302046c4ca8a0f04d20c0c3ee87db23460d840008d9f0c761b04179862d0b8201e46dc89a900761f847ea83072352167c26e40479576051a01dc03b008e27fa020c385028d00ee0008053008201940878a01007627e404a895f18ce256c4d2404196e201944b38041166e043c500803b0cc617f43ed87e70b6e16d48d1875515822d4c35e845b00f22c947b08cfb1ea50196258803a808f12ec01dc979008e094c4fb805300ca22e40b98047128a27e401d8a010cda01040c58593028e) (q (ReplayFast.packedGroup 6 0x9ec029807a80ef130c010406f896a0082026c0010532008200dc0530035000601084b50001012e0e18147168637ec6d2802f02ed00067d980210c8e1ff402681450cd2164c2de80770cea0cb400085df0096069418b8897104e1084045809b0739012e33a800d0042191c2c9804b00ee00043fe804d028a051c33485bd038a050417c811701362a0c17982fe809b00840378087003e070c1cb81470cd2130c07781f502c20132043c087004201bc1cb800d03c202ec0e186691be221d4261808d81de067482740878ffa1daa040d20100c901f633a808680ef206c037c5930041012e0849398806b06f468f87350e5e1f0c959826b02dd008600681e10042007415c800d03f6001a010c073001a076c01b855303fa07b4018933d0042347c052402198b6347c05f400d80921acc2e68f37084a012c006802106220c542c78147006a16340cd81fd038607646b780370076060c5f4854f20c61ecc3dd87bd0e961de439c806f07060f9c0bf80cd221a104c0e7820703ae036c12d406f861e053a01ac0210b1a0072010c04b0d66173400680210b7e163401a85f31e6e01242c78f0b016602640fe8199006e30fc0d8814c806b01240b94021804216340e1800d03b244142e68241223900860e1858d057210940ec8293058200342c6858f009612dc0a38397035a442411e90f6801b163c2e686b31ade3ecc006858d1e1a07f402580490306109401d8671028e094417b8199108620a40cd81d923aa0e0c01a400d828e012c024800d004201f404c80a308d213ec01d858d02ca00dc0b581fd0736110c8c8404b80de012c2de81991e6e012435986750b1a01dc130800b090e01540fe848516f202ac21b842300f320f401b4077884a01bc02585cd0d6601dc19c8f8d1f2235bc12740778b1a012433a86b30b7a121c02a81fd03b230fc01b406f8b7a1acc2e6858d03fa06642f980370a9e19bc2c7804916f205942d09333021e4d24145803b01d613f40e8404b8b7a06642e686b300ee03e403b8f3701622462024c04b097604ec25d8025007600dc1f384bb006e07f425c8d2d0092170c31c4049806e051c0128d2d096200ec2e18049009606b4321814f037a058a025c6511f66116c15581f6809316fc00580b8807b110c0a34035a32e052a013c47701fd007635f825f215200740138035025a00f4943808d011e0a3419f928f10f900f6013803502ae04b201ac027002a00742df81cb072e00d4678858500de01e409b891c806b007400a83970396009c2df82f301e2051c12f86bf006a17cc024809d030a1f4401e8357046a012c2ca8861038e39042e6857b034234c41948707055e068a01ec25f0d7e16fc2f985c3007a07f2024c25f0d7e16fc01a85f30b86007400a81cb03fa0bcc5d5803d83de329c01b4035804e0bcc854825f0b7e11542338bab01263432013c035002a0074179825f0b7e03b4013855d012a080201ac015003a007c02a814703fa00d41c28131007a1f5401b401f85e616fc00f82d2806b0bcc35f85bf123a019a00ac01d002a0bcc01a8b2d003a0bcc12f85bf250e056479a80ca806b310c01d801d05e6097c35f85bf031e01242f98ddf0b2a17342e7809500ce4be40ef92871c1200d2024c25f003a0bcc35f8c43031e012404a803b255a49545be846917ca3ce49439265006b3cd43e7401d806e07f4179825f0d7e16fc00e84590be6170c01a927d015e0bfa01ac1fd0d7e097c00e85bf0b1e076c22c85f307da200c3c687350966020405485d11e2a10fc06882f701a600ec08d87d10f22130415e81a3061a00d49aa823301b9046e00e80810152097c2df80d1067e0bcc26091e105b205ea069c0a10d850346678858502ae04b4411408184be1afc2df801d08b217cc2c790a917e233c42ea80d10ca222fa00ec081003a21bc232845321520a042c2401d810216fc12f869b10de114c23280d3057a049c040886f08ca046c854801c824f119422990a910e205f208dc25f05e616fc040886f08ca2eac0f7869b02e6163c0fe889f03b617140da81270436046a069c2f32152097c2df831319e216141578bab0312056c04993a28103163c179825f0d7e16fc09e80810fa2034c8918e69057a0c3417040d384be1afc04087d1055e0552040c4c1027a0cfc35f85bf04be163c179808105b221f403340af83de034a040c2f31cd202bc0409285105d04f62c28cf10d7e16fc179927700cd0026004813c83fb002450841fb8012255a0fcc009053507ce00488c28267002409941f180120bb2093c009024d0556004815483db002416441db8012285a0ecc009080d075e0048a7c839f00245c841cd80122baa0e5c0090f5506fe0048c2a836f00245aa41b5801230a20d6c009191d06ae004852e8353002416841a38012075a0cfc009171d066e00486c4830700243e2418180121fa20b9c00910d105ae004888e82cb0024451416380122b9a0a7c00916b9052e0048c38829300244a6413b8012279209cc00912d104c60048b6a8237002455a410f8012218a075c00910c903760048cdc818f002460640bf80122e9205bc0091385029e00489ae814b002453340978012287a03fc009146d01ce004898280bb002452740598012296a028c009133100f60048a92807300244f940378012286a018c009044500a633c827100c9007e79a8c4b042d) (ReplayFast.packedGroup 6 0x1fa002c4b5003a07640fe8005006e30fc8318533001a1ef2002c5a90009002625a8021057e12c40c581f1217612d400481fc802b12d40168005002a07f4010845b096e062c15f81f11c2e42ec038800b007500b6002802d1f8e037c25a801b03fa000400e85a9027206ac2db851900e500b625a801b00f207f200ac4b7096a008415e84b5005a446400a8042805b12d401084b10071001625a800503fa12cc010813b027200b40288072800b12d40024043896a076201dc1cd00e500e615f818b03e2439201ad17f1f4e01848c14021896a00d40218471004204e201ac073008611c4014854b006a037c09c81fd0b6e20c201ac471096a12640fe8f0d06f2000401a85b700360084014854b00e606f42b287b91e32025a010c01b00e600040d58020806b12d40218138804700d401d8039008a2302008c011004603ca03bc4bd096212ec0d1406fa03e45a4106911880a30b8c0284067a132044c8724005802a0012032c18b057e125c0fc40298cb200a2031c3b5028d01861db8146809f0ee40a3404d8776051a025c061028d01260318146807713d401d40458a4200ea01cc525007500d623c803a806719dc01d40318c2e0112015c2c70039009e07a81e0804b03bc13740218f0a07f200dc0210962006a010c14903fa00dc01081b9027206a40db801b0b82002c07b4021804206a40db801b0a9e16f407b80a1014e002c09c8125016e141c2e185a500e5008600d81b7004a025a00dc173030202840fe80a7029201cc10d8036803300cc6518720801f130c962400d8e7209da000c03100020064010800d03c226540488a0c8003006c00c80210002003c0508027009a00342ca802b006a012401c8c3501122e9a024cae301122b3a01cc019001a013401080270002003c050802b006a06ec30382590e4207ac4c681d313c100d65998b59162e123455e402b8036051c02480210002003c0508019005628ac1c180ac80570e0c2da81bb01b6159c4c987bd0e7205e200dc0210002003c050804d004e003402485930336070c0ed817303fa076415c854d1c76330200cc0210002003c050802b003629045248019028e164c02e40198056012400d80210002003c0508a2b003239446f1402b804e24f200dc14900320084000800f0142013402485931272051c4a4854d041628bc51484c3009e231a00cc0210002003c050804d001a076c2c98a87146629645558a4b028e0e0c171400f809a0034024801900360064006897f001a01340138019137e2594024800d009a0084013800f05ee00c400c802b0c0e1d3c12c833309864562015cbe7160a314c1528b84803700ec33884c714662aac10f8a4a803300c42c9804d0386003401081e1004e012401a85df00324e6400986690952130c25a818b24a2042a00cc675001a00c432380210002003c18e803500361a9400c85dd0b260134334802b0986051c0e1904b0dee05da015c669028e070c37b817525be130c928802b2226445c856911b06be400201ac04d0dee1acc01886470d4e1284018804d0386003401081e10cd21a7a018c00d0042009c0f082e8805b0e0c0a3400f8d6643540138021005a19a415f84b7001d00b6328802d009a00840008fd30d661aa42eb85dd0b8600ec338800d009200d41338279007212d40ed8037030207f47868031187e1884368910b02660de490383e507ce1d04780846b029d00e60138021009a012401c8593098606bc0e18e8f031603bc250804b10ce05b40914039809201540268021001a076c01b8ee5007211b409c86cb00a1003e01b804900aa01340074035804200046ff867509360192016c00d0cea059c328801a804f0134010811d00010086006806700420a9c2ca40218cea00840818067009a003417a85950d6636cc138831b0ca6003433a86690a3603ec27680fc8043019c0a3804d0ca6003402486b30cea4e2c74986a706360bd406a8877006a01bc03b8a0f03c61e5401384cd0042048401640778cea01240068653009a019c35986a727160c6c74982f501aa051c01a806f10ee142c17b80770dee19bc0e184c3031631b47008d3b189a19bc636882c80ef19d4024800d0ca6013403386b30d4e4e2c18d8e9305ea03540a3803500de1bdc61f406f80aa139c01384cd004100d60ed803703fa06fc0b9803480cf013400686b30b26076c0fe806727163a4c17b8139016e08a40a44067809a164c0ec81fd006e194c00686b30cea170c081892903de019c17a831b1b663abc18c892d0035019e2c98037009a07f40ec85c3125219d4081800d03b600c492f87bd0e720bbc03381ce801f003c0fe40679a3e029a01acde3006901362df86b30cea002c033403582c6031c01a814e804311cc07391608037054c68c80d90101003e0ec8c3e800300040108647001a1acc33a85931f6601dc0b4801b001e126c35390c7192e2424476804d028e19a42ee93ab00962aea026c0210c8e000435980770cea00342c98fb30036003c24d86a708f6051c037800b056e063402685dd01da2aea00dc1090761003e7d980210c8e1acc33a82bb001e16fc005848510860394067400f8042191c000807702d212bc03d800d00fa164c0a380490cea19a4026808715764944008800f0035021e0e18cb1258a30bc6f888a5129e229a03dc0210b2601bc323800d0cea026c464839d0022))) (q (ReplayFast.packedGroup 6 0x6a005c0230042002c0c6887d0069001600780030042001400a80111f46011c7b788750bca17bc6f893090bea1bda008c0230042004401192c500360084002934f008a061c01e8003000a01540118025008225d49b882250032014200ac00f004e000c01180210b7a005496292d7038a0b2c2f94015804221f40238f6f0dee002c038400f801a005c0018023004200146fd86e115463cac7b78161004637ec43e800b0069000e010800500be000c02180490096003c00d804f009a00540238aa325a244540f281dd000d005601188ab00420034254849d025200a40048d7f051e0ec484a904f06b611740629113036637aa007c00d0086005c001805f0046001401685e50bba17bc00f84a9093e005495181c300d2002c2ae930900ae003a00ac4a90006017c0108005001a00b46f88015053a0184064802b00a6021200fc5ef0bba1794001801f00b100ae0158032803f0034094802d003e070c0148069001600e42ae405980be035c6f89309048e0412021c023000a010201cc00d005a3f9c1548cad054500ae7d181e922c9002600680590011007e006924d1bf1003e00f88e900b640c2006c0050046008401d803700820034474810705b9003602080ef00aa003c0158043001a00e4455404181de007c0ce80412061015e003806b00ae15ac9d940158542459a006c00d0029016e0069158806300340184059801a48da004c78b00110146006846e808700346364041801a4bd201ad28b001100b63268008804f1ae4004401b8012164c00484c3001a002400d84bb0315006e00484bb21ca00140139053003622dc016805922fd00b6002800d0036229c4558aa318da06ec88c4027800a03ba00dc02700363e9a013c009097e00240888d25203e009c766934f20962bd496b905322fe44648b480671f6a04ac25486ed0c9a460c24f929d06ba0eac11e856901fa001a013c111006e007e006818a80370034088801b21ca00dc0c5401b8012017c08c8aa920a602d425484bf00690046005818c801f002400684bb12d500360048669001200340138023000a03bc01d8593008a3cac00780491285003e0048593001a009c011800501de00ec453891700360544007856d045623aa006c009000a008c0ce80270b26000403b8055007623a4012800d002209544ae82f31e8616fc00f80430b0a478443e8aa308ba057c1d880c1008d009e004859300120974013402b808a00b2013c02b0046001400080250076003402880e311d2004402082551152010c551802680b301049b840518012008c00280ef00760114795801b02a2003c2b681e1000e079ca03401b8012001401180ef007601147958dad0c96013400d904f093a030c81a80fd0269011682592c500ea49448279053013e004c03183b120a100ae00485930056008c002819d01de070c59c402b80460014077819d1b5a0bcc7a185bf003e097c2c2935700563cac0af91e10182050c8298aa3009a0232021c1910077163400440398082088201bc4bb00110046004800509864dc2007c009000a003c26180ef033a17742f7905704824112007c009001e0044179876d10fa16342df825f0b0a4d5c0af80c116f2118498487d28023002400781c3098600242a180bd031222442c685ef02ba057c43e8df10f160782007c0090002001435d858d1e8600dc00781c30bde0d640368685007237c40ee8dc5034e00440e0805b027e00bc019403980123d0c0e18005098603bc0ce8b38801f003c00440378012003c002839707fa3d0c96881c911921c747ca8b3906561bdc7b7900121762b6404181191a21004600280108067445488980611edd00b60248f2a804f00242c68af5038649347d1825f10f1008e2618008801b002425d897b0b26003401e897512fa008c0138033025d009e0008937130a00144bb80090b2612ec4bd8041103e1e343c487b90f52083c8ec895102e23832011c00912fa000400680e10976001402a84c30b26002c116801d0b1a00940118049009a288452585b71a41008e0e1800501de3cac0b08f6e80373cac0279050801b24dc004800d094a12ec4bd801b001219a4016887c8037002400080e10b26012400684a50952127c25d897b0cd2163400d802d1f4e3ea401185dd17162e147d5869700ae009c7d0402d8012130c2c980051a4a4d3c96b8af511224b140ea8c0f00de0892011c009001a043433484c30b2600147d385ef00463e8c5a1839715463cac22f841d1e4e4d4c31f40238012164c00282730082117c227886b0155006e004858d0cd203842c98049001a12a4002812b03c23e9c2f785dd1be2015c5518b8516ce01047d1400d8012038425d897b005a19a400484c3000a03bc0068da5258a00240338150801b0024261800501de12ec8f0876d0b1202f4000811f0b92008c0e1909b00360032016c009098603842c9801d05e6001407785bf003e16147a1887d0b12057c06040218b26002200ec6690011006e28680e8802b26dc0c988b680130004004400d9ede41e408a90348013067c00d81fd006e16bc0398d670291001625a8009003a12d425b84b10012002c00284b300420afc0c581f11c2e47b40388f5f0072013c02690e121be12a403240098386001625b84b1096a008415e84b5001200740f9801503fa12cc01081d9000a42ec4488f6f0092013402e805905c6) (q (ReplayFast.packedGroup 2 0x27c004807510f9001e0068285051e0ec4009835b24a23e8c7a08f2b007e031408086fb0d8e06540cb800726123e3a008c00d00623dbc0048836801700340d8845d006200241d84005801e000c0118021000a2bd402385dd0bde3eac1208f96800b003c001802300420014005802f1ede445488992c500c6) (ReplayFast.packedGroup 1 0x3a000401b803b0006008c010800d001e0014254849d025200a40058011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39983 : (runProg 6 (evenMask 217) (s39983,get4 s39983 0) p39983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h78 h84 h90 h107 h108 h110 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z6949 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5035 u14 14) u78 78),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1928,Z5527,Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z6293,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R Z4406 u117 117),Z7219,(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨(R Z1312 u28 28),(R Z5138 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5704 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),Z6450,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z4832 u114 114),Z7503,(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1560,(R Z5294 u117 117),Z1560,Z1560⟩,⟨(R u62 Z2356 62),(R Z5842 u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,Z6644,Z3428,Z3428⟩⟩,⟨⟨Z801,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z7747 u28 28),Z801⟩,⟨Z1723,(R Z5401 u90 90),Z1723,Z1723⟩,⟨(R u116 Z2649 116),(R Z6062 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3692,Z6810,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4050 u14 14) u78 78) u84 84),Z7009,(R u65 Z30 65)⟩,⟨Z1112,(R (R Z5057 u84 84) u90 90),Z1112,Z1112⟩,⟨(R Z1971 u110 110),Z5571,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2959 121),Z6328,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4658 u117 117),Z7265,(R u71 Z324 71)⟩,⟨Z1385,(R Z5171 u84 84),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5736,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3254,(R Z6494 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z575,Z4884,Z7541,Z575⟩,⟨(R Z1600 u87 87),(R Z5326 u90 90),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u107 Z2438 107),Z5918,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3509,Z6724,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4968 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u114 114),(R Z5425 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2735,Z6114,Z2735,Z2735⟩,⟨Z3753,(R Z6839 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4092 u14 14) u78 78),Z7106,(R u65 Z62 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5077 u84 84) u90 90),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2030,(R Z5613 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z6368,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,(R (R (R Z4747 u14 14) u78 78) u117 117),Z7408,Z386⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5200 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5768 u114 114),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6536 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z7592 u28 28),Z599⟩,⟨Z1639,(R Z5351 u90 90),Z1639,Z1639⟩,⟨(R u108 Z2497 108),Z5982,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3579,(R Z6754 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4987 u14 14) u78 78) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,Z5453,Z1845,Z1845⟩,⟨(R u126 Z2818 126),Z6176,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3789,Z6864,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z157,(R Z4182 u84 84),Z7157,Z157⟩,⟨(R u120 Z1224 120),(R Z5107 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2073 120),Z5652,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6408,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z450,(R Z4794 u90 90),(R Z7446 u28 28),Z450⟩,⟨Z1487,(R Z5262 u114 114),Z1487,Z1487⟩,⟨Z2313,Z5818,Z2313,Z2313⟩,⟨Z3353,Z6582,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4930 u14 14) u78 78),Z7668,(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R Z5374 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u52 52),Z6020,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3642,Z6785,Z3642,Z3642⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5007 u14 14) u78 78),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u116 Z1863 116),(R Z5490 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2913 120),Z6224,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3861,Z6896,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z3974 u14 14) u78 78),Z6960,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1082,(R (R Z5040 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1934,(R Z5536 u114 114),Z1934,Z1934⟩,⟨(R u57 Z2947 57),Z6300,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4474,Z7232,(R (R Z272 u5 5) u14 14)⟩,⟨Z1358,(R (R Z5144 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2154,(R Z5711 u114 114),Z2154,Z2154⟩,⟨(R u126 Z3201 126),Z6460,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4839,Z7514,(R u107 Z529 107)⟩,⟨(R u23 Z1568 23),(R Z5301 u114 114),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R Z2370 u14 14),Z5852,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3441,Z6664,Z3441,Z3441⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4953 u14 14) u78 78),(R Z7754 u28 28),(R Z806 u78 78)⟩,⟨Z1734,(R (R Z5406 u90 90) u114 114),Z1734,Z1734⟩,⟨Z2659,Z6078,Z2659,Z2659⟩,⟨Z3708,Z6815,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7048,(R u65 Z34 65)⟩,⟨Z1118,(R Z5062 u84 84),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5579,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z6346,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4734 u14 14) u78 78),Z7295,(R u71 Z331 71)⟩,⟨Z1391,(R Z5177 u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5741 u114 114),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3259,Z6502,Z3259,Z3259⟩⟩,⟨⟨Z580,(R (R Z4890 u114 114) u117 117),(R Z7568 u28 28),Z580⟩,⟨(R Z1605 u87 87),(R (R Z5334 u90 90) u114 114),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u107 Z2446 107),Z5960,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3534,Z6737,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4973 u14 14) u78 78) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5433,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨Z2744,(R Z6130 u28 28),Z2744,Z2744⟩,⟨Z3759,(R Z6845 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4100 u14 14) u78 78) u114 114),Z7123,(R u65 Z66 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5630,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u121 Z3046 121),Z6376,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4752 u84 84) u90 90),Z7416,(R u1 Z396 1)⟩,⟨Z1464,(R (R Z5204 u90 90) u117 117),Z1464,Z1464⟩,⟨(R u108 Z2282 108),Z5773,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3320,(R Z6548 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114),Z7599,(R (R Z625 u5 5) u15 15)⟩,⟨Z1644,(R Z5358 u90 90),Z1644,Z1644⟩,⟨(R Z2504 u110 110),(R Z5990 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3596,Z6759,Z3596,Z3596⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4992 u14 14) u78 78),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u116 Z1850 116),Z5462,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u23 Z2840 23),Z6184,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨Z3806,Z6884,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z4274 u90 90),Z7189,(R (R Z164 u3 3) u8 8)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,(R Z5668 u117 117),Z2078,Z2078⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6416,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z462 u14 14),Z4800,(R Z7452 u28 28),(R Z462 u14 14)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨Z2320,(R Z5823 u114 114),Z2320,Z2320⟩,⟨Z3372,Z6600,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4935 u14 14) u78 78),(R Z7692 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6032,Z2613,Z2613⟩,⟨Z3651,Z6792,Z3651,Z3651⟩⟩,⟨⟨Z982,(R (R Z5013 u14 14) u78 78),Z982,Z982⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5495 u114 114) u117 117),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u120 Z2920 120),Z6240,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3866,Z6904,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,Z6966,(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5045 u14 14) u78 78) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,(R Z5547 u117 117),Z1945,Z1945⟩,⟨(R u121 Z2951 121),(R Z6309 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4566 u114 114),Z7243,(R Z294 u78 78)⟩,⟨Z1369,(R (R Z5153 u84 84) u117 117),Z1369,Z1369⟩,⟨Z2161,Z5716,Z2161,Z2161⟩,⟨(R u126 Z3208 126),Z6469,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z546,(R Z4853 u114 114),(R Z7522 u28 28),Z546⟩,⟨Z1583,(R Z5309 u117 117),Z1583,Z1583⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R Z5859 u114 114) u117 117),(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,⟨Z3449,Z6688,Z3449,Z3449⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4958 u14 14) u78 78),Z7803,(R Z810 u78 78)⟩,⟨Z1749,(R (R Z5413 u90 90) u117 117),Z1749,Z1749⟩,⟨(R u116 Z2700 116),Z6092,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3715,Z6822,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4070 u14 14) u78 78),(R Z7072 u28 28),(R u1 Z38 1)⟩,⟨Z1124,(R (R Z5067 u84 84) u114 114),Z1124,Z1124⟩,⟨(R u71 Z2012 71),Z5596,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6354,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4738 u14 14) u78 78),Z7337,(R u71 Z363 71)⟩,⟨Z1427,(R (R Z5188 u84 84) u117 117),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5748 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3291 126),Z6510,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z586,(R Z4899 u117 117),Z7580,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z5968,Z2463,Z2463⟩,⟨Z3564,Z6743,Z3564,Z3564⟩⟩,⟨⟨Z864,(R (R Z4978 u14 14) u78 78),Z864,Z864⟩,⟨Z1814,(R Z5439 u117 117),Z1814,Z1814⟩,⟨(R u62 Z2780 62),Z6136,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3764,Z6851,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4114 u14 14) u78 78),(R Z7130 u28 28),(R u65 Z70 65)⟩,⟨Z1182,(R (R Z5087 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2061,Z5637,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6383,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4762 u84 84) u114 114),Z7426,(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z5212,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2286 108),(R Z5778 u114 114),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3327,(R Z6560 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4921 u14 14) u78 78) u90 90),Z7613,(R Z646 u78 78)⟩,⟨Z1654,(R Z5363 u90 90),Z1654,Z1654⟩,⟨(R u57 Z2515 57),Z5998,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,Z6766,Z3616,Z3616⟩⟩,⟨⟨(R u23 Z922 23),(R (R Z4997 u14 14) u78 78),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u108 Z1855 108),Z5468,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2859 120),(R Z6194 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3830,Z6888,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4292 u90 90) u114 114),Z7197,(R Z190 u84 84)⟩,⟨(R u121 Z1274 121),(R Z5126 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5685,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6426,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),Z4812,Z7469,(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R Z5828 u117 117),Z2339,Z2339⟩,⟨Z3380,Z6612,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R (R Z4939 u14 14) u78 78) u90 90),Z7711,Z758⟩,⟨(R u65 Z1701 65),(R (R Z5391 u90 90) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z6042,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,Z6798,Z3663,Z3663⟩⟩,⟨⟨(R u23 Z1025 23),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1902,(R Z5505 u117 117),Z1902,Z1902⟩,⟨(R u120 Z2924 120),(R Z6256 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3875,Z6918,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R Z6992 u28 28),(R u65 Z26 65)⟩,⟨Z1105,(R (R Z5050 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1956,(R Z5562 u117 117),Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z6314,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4624,(R Z7252 u28 28),(R u71 Z318 71)⟩,⟨Z1378,(R (R Z5166 u84 84) u114 114),Z1378,Z1378⟩,⟨(R Z2187 u110 110),Z5730,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3232 u64 64),Z6476,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z557,Z4867,(R Z7526 u28 28),Z557⟩,⟨Z1591,(R Z5320 u90 90),Z1591,Z1591⟩,⟨Z2431,Z5886,Z2431,Z2431⟩,⟨Z3472,Z6716,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4964 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1760,Z5420,Z1760,Z1760⟩,⟨Z2723,Z6104,Z2723,Z2723⟩,⟨Z3738,Z6830,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4078 u14 14) u78 78),(R Z7097 u28 28),(R u1 Z42 1)⟩,⟨Z1128,(R Z5072 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z5606,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6362 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4743 u14 14) u78 78),Z7400,(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5194 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5762 u114 114),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6524,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z590 108),(R (R (R Z4906 u14 14) u78 78) u84 84),(R Z7588 u28 28),(R u108 Z590 108)⟩,⟨Z1634,(R Z5345 u90 90),Z1634,Z1634⟩,⟨(R (R Z2480 u44 44) u64 64),Z5975,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3570,Z6750,Z3570,Z3570⟩⟩,⟨⟨Z877,(R (R Z4983 u14 14) u78 78),Z877,Z877⟩,⟨Z1825,(R Z5448 u114 114),Z1825,Z1825⟩,⟨(R u62 Z2792 62),Z6158,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3780,Z6858,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4126 u84 84) u90 90),Z7137,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z5097 u84 84),Z1193,Z1193⟩,⟨(R u120 Z2068 120),(R Z5642 u114 114),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6400,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4787 u90 90),Z7436,(R u65 Z430 65)⟩,⟨Z1479,(R Z5231 u117 117),Z1479,Z1479⟩,⟨Z2300,(R Z5784 u117 117),Z2300,Z2300⟩,⟨Z3339,Z6572,Z3339,Z3339⟩⟩,⟨⟨Z651,(R (R Z4925 u14 14) u78 78),(R Z7646 u28 28),Z651⟩,⟨Z1658,(R Z5368 u90 90),Z1658,Z1658⟩,⟨(R (R Z2556 u114 114) u117 117),Z6006,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3632,Z6779,Z3632,Z3632⟩⟩,⟨⟨Z958,(R (R Z5002 u14 14) u78 78),Z958,Z958⟩,⟨(R u108 Z1859 108),(R Z5482 u114 114),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2908 120),Z6206,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3854,Z6892,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4350,(R Z7205 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5133 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5696 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6438,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z496,Z4825,Z7494,Z496⟩,⟨Z1554,Z5287,Z1554,Z1554⟩,⟨(R Z2346 u110 110),(R Z5834 u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z6630,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u15 15),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z7738 u28 28),(R (R (R Z782 u8 8) u14 14) u15 15)⟩,⟨Z1712,(R Z5396 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z6052,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3677,Z6806,Z3677,Z3677⟩⟩,⟨⟨Z1054,(R (R (R Z5030 u14 14) u78 78) u114 114),Z1054,Z1054⟩,⟨(R Z1922 u117 117),(R Z5515 u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z6272,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,Z6939,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,Z6954,(R u1 Z6 1)⟩,⟨Z1076,(R (R (R Z5036 u14 14) u78 78) u114 114),Z1076,Z1076⟩,⟨Z1929,Z5531,Z1929,Z1929⟩,⟨(R u57 Z2944 57),Z6294,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z4416,Z7220,(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6452,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z520,(R Z4834 u117 117),Z7506,Z520⟩,⟨(R u23 Z1562 23),Z5296,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u62 Z2360 62),Z5845,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z6650,Z3430,Z3430⟩⟩,⟨⟨Z803,(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z7749 u28 28),Z803⟩,⟨Z1724,(R Z5402 u90 90),Z1724,Z1724⟩,⟨Z2651,Z6068,Z2651,Z2651⟩,⟨Z3696,Z6811,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4054 u14 14) u78 78),Z7017,(R u65 Z31 65)⟩,⟨Z1113,(R Z5058 u84 84),Z1113,Z1113⟩,⟨(R Z1972 u110 110),(R (R Z5573 u114 114) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2960 121),Z6330,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4668,Z7267,(R u71 Z326 71)⟩,⟨Z1388,(R (R Z5172 u84 84) u114 114),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5737,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3255,(R Z6496 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u108 Z576 108),(R Z4885 u117 117),Z7545,(R u108 Z576 108)⟩,⟨(R Z1601 u87 87),(R Z5328 u90 90),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u107 Z2439 107),Z5954,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3512,Z6725,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4969 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5427 u117 117),Z1765,Z1765⟩,⟨Z2740,Z6118,Z2740,Z2740⟩,⟨Z3754,(R Z6840 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4094 u14 14) u78 78),Z7112,(R u65 Z63 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5078 u84 84) u90 90),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2041,Z5615,Z2041,Z2041⟩,⟨(R u57 Z3031 57),Z6370,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4749 u14 14) u78 78),Z7412,Z387⟩,⟨Z1447,(R Z5201 u90 90),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5769,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3317,(R Z6538 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z7594 u28 28),Z618⟩,⟨Z1640,(R Z5352 u90 90),Z1640,Z1640⟩,⟨(R u108 Z2498 108),Z5984,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3589,Z6756,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4989 u14 14) u78 78),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u108 Z1846 108),Z5454,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,Z6178,Z2825,Z2825⟩,⟨Z3801,Z6868,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z161,(R Z4184 u84 84),Z7166,Z161⟩,⟨(R u120 Z1228 120),(R (R Z5109 u84 84) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2074,Z5653,Z2074,Z2074⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6410 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4795 u90 90) u117 117),(R Z7447 u28 28),Z456⟩,⟨Z1490,Z5263,Z1490,Z1490⟩,⟨Z2316,(R Z5819 u117 117),Z2316,Z2316⟩,⟨Z3355,Z6584,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4931 u14 14) u78 78) u114 114),Z7673,(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u52 52),Z6026,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3644,Z6786,Z3644,Z3644⟩⟩,⟨⟨Z971,(R (R (R Z5008 u14 14) u78 78) u117 117),Z971,Z971⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5492,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u120 Z2914 120),Z6230,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3862,Z6898,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u14 14) u78 78),(R Z6961 u28 28),(R u65 Z19 65)⟩,⟨Z1083,(R (R Z5041 u14 14) u78 78),Z1083,Z1083⟩,⟨Z1935,(R Z5538 u117 117),Z1935,Z1935⟩,⟨(R u57 Z2948 57),Z6302,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z286,(R Z4498 u117 117),(R Z7238 u28 28),Z286⟩,⟨Z1360,(R Z5146 u84 84),Z1360,Z1360⟩,⟨(R Z2157 u44 44),Z5712,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3203 126),Z6462,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4843 u114 114),Z7515,(R u107 Z535 107)⟩,⟨(R u23 Z1571 23),(R Z5302 u114 114),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2401,(R Z5855 u114 114),Z2401,Z2401⟩,⟨Z3443,Z6672,Z3443,Z3443⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4954 u14 14) u78 78),Z7769,(R Z807 u78 78)⟩,⟨Z1735,(R (R Z5407 u90 90) u114 114),Z1735,Z1735⟩,⟨Z2665,Z6080,Z2665,Z2665⟩,⟨Z3710,Z6817,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4062 u14 14) u78 78),Z7050,Z35⟩,⟨Z1119,(R Z5063 u84 84),Z1119,Z1119⟩,⟨(R Z1976 u110 110),(R Z5582 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2964 121),Z6348,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z7297 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1392,(R (R Z5178 u84 84) u114 114),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5742 u114 114),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3260,Z6504,Z3260,Z3260⟩⟩,⟨⟨(R u108 Z581 108),(R Z4892 u114 114),Z7572,(R u108 Z581 108)⟩,⟨Z1606,(R (R Z5336 u90 90) u117 117),Z1606,Z1606⟩,⟨Z2451,Z5962,Z2451,Z2451⟩,⟨Z3543,(R Z6738 u28 28),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4974 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5435,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨Z2745,(R Z6131 u28 28),Z2745,Z2745⟩,⟨Z3760,(R Z6847 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4104 u14 14) u78 78),Z7127,(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5083 u84 84) u90 90),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5631,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6378,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4753 u84 84),Z7417,(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z5206 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2283 108),(R Z5774 u114 114),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3321,(R Z6550 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z638,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z7604,Z638⟩,⟨Z1649,(R (R Z5359 u90 90) u117 117),Z1649,Z1649⟩,⟨Z2507,(R Z5992 u28 28),Z2507,Z2507⟩,⟨Z3613,Z6761,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4994 u14 14) u78 78),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5463,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u23 Z2843 23),Z6186,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z3809,Z6885,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R Z4276 u90 90),Z7191,(R (R Z166 u3 3) u8 8)⟩,⟨(R u57 Z1242 57),(R (R Z5121 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨Z3124,Z6418,Z3124,Z3124⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4803,Z7461,(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,(R Z5271 u114 114),Z1498,Z1498⟩,⟨Z2332,(R (R Z5824 u114 114) u117 117),Z2332,Z2332⟩,⟨Z3373,Z6602,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4936 u14 14) u78 78),(R Z7696 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6034,Z2632,Z2632⟩,⟨Z3656,Z6793,Z3656,Z3656⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5014 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5497 u114 114),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6244,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3868,Z6906,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R Z6972 u28 28),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5046 u14 14) u78 78) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,Z5550,Z1949,Z1949⟩,⟨(R u121 Z2952 121),(R Z6310 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4570,(R Z7248 u28 28),(R Z295 u78 78)⟩,⟨Z1372,(R Z5155 u84 84),Z1372,Z1372⟩,⟨(R Z2162 u44 44),Z5725,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6471,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z547,(R Z4855 u117 117),(R Z7523 u28 28),Z547⟩,⟨Z1585,Z5312,Z1585,Z1585⟩,⟨(R u107 Z2428 107),(R Z5862 u114 114),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,Z6708,Z3469,Z3469⟩⟩,⟨⟨Z811,(R (R Z4959 u14 14) u78 78),Z811,Z811⟩,⟨Z1751,(R (R Z5414 u90 90) u117 117),Z1751,Z1751⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6098,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3733,Z6823,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4072 u14 14) u78 78),Z7075,(R u1 Z39 1)⟩,⟨Z1125,(R Z5068 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2013 71),(R Z5602 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6356,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4739 u14 14) u78 78),(R Z7355 u28 28),(R u71 Z364 71)⟩,⟨Z1430,(R (R Z5189 u84 84) u117 117),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5749 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6512,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4900 u117 117),Z7581,(R u108 Z587 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5341 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2469,Z5970,Z2469,Z2469⟩,⟨Z3566,Z6747,Z3566,Z3566⟩⟩,⟨⟨Z866,(R (R Z4979 u14 14) u78 78),Z866,Z866⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨(R u62 Z2781 62),Z6139,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3775,Z6853,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4116 u14 14) u78 78),(R Z7132 u28 28),(R u65 Z71 65)⟩,⟨(R u23 Z1183 23),(R Z5090 u84 84),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u120 Z2062 120),(R Z5638 u114 114),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),Z6384,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u84 84) u117 117),Z7427,(R u65 Z422 65)⟩,⟨Z1474,(R Z5216 u114 114),Z1474,Z1474⟩,⟨(R u108 Z2287 108),(R Z5779 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3331,(R Z6566 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4922 u14 14) u78 78),Z7622,(R Z647 u78 78)⟩,⟨Z1655,(R Z5365 u90 90),Z1655,Z1655⟩,⟨(R u57 Z2518 57),Z6000,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z6771,Z3618,Z3618⟩⟩,⟨⟨Z926,(R (R (R Z4998 u14 14) u78 78) u117 117),Z926,Z926⟩,⟨(R u116 Z1856 116),(R Z5469 u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2868,Z6198,Z2868,Z2868⟩,⟨Z3833,Z6889,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4294 u90 90),Z7202,(R Z191 u84 84)⟩,⟨(R u121 Z1276 121),(R Z5127 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z5686,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6428,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4813,Z7489,(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5276,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u110 110),Z5830,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3412,Z6618,Z3412,Z3412⟩⟩,⟨⟨Z777,(R (R (R Z4940 u14 14) u78 78) u90 90),Z7713,Z777⟩,⟨(R u65 Z1703 65),(R Z5392 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z6044,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3670,Z6799,Z3670,Z3670⟩⟩,⟨⟨Z1032,(R (R Z5019 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1919,Z5508,Z1919,Z1919⟩,⟨(R u120 Z2928 120),Z6260,(R u120 Z2928 120),(R u120 Z2928 120)⟩,⟨Z3876,Z6932,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u117 117),(R Z6993 u28 28),(R u65 Z27 65)⟩,⟨Z1107,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1107,Z1107⟩,⟨Z1957,Z5565,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6316,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4636 u117 117),(R Z7254 u28 28),(R u71 Z319 71)⟩,⟨Z1379,(R Z5167 u84 84),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5731,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3233 u64 64),Z6484,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4877 u114 114),(R Z7528 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1592,(R (R Z5321 u90 90) u114 114),Z1592,Z1592⟩,⟨(R u107 Z2433 107),Z5890,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3475,Z6718,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4965 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u114 114),Z5421,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2726,Z6108,Z2726,Z2726⟩,⟨Z3739,Z6831,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4080 u14 14) u78 78),Z7100,(R u1 Z43 1)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5073 u84 84) u90 90),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u71 Z2021 71),Z5607,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R Z6363 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4744 u14 14) u78 78),(R Z7401 u28 28),(R u71 Z368 71)⟩,⟨(R Z1443 u90 90),(R Z5195 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5763,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3303 126),Z6530,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z591 108),(R (R (R Z4907 u14 14) u78 78) u84 84),(R Z7589 u28 28),(R u108 Z591 108)⟩,⟨Z1635,(R (R Z5346 u90 90) u114 114),Z1635,Z1635⟩,⟨(R u108 Z2485 108),Z5976,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3572,Z6751,Z3572,Z3572⟩⟩,⟨⟨Z879,(R (R Z4984 u14 14) u78 78),Z879,Z879⟩,⟨Z1831,Z5449,Z1831,Z1831⟩,⟨(R Z2795 u56 56),Z6168,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3782,Z6860,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4128 u84 84) u90 90),Z7145,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5100 u84 84),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R u120 Z2070 120),Z5645,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3071,Z6402,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4789 u90 90),Z7437,(R u65 Z431 65)⟩,⟨Z1481,Z5237,Z1481,Z1481⟩,⟨Z2304,(R Z5785 u117 117),Z2304,Z2304⟩,⟨Z3341,Z6574,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4926 u14 14) u78 78),(R Z7647 u28 28),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5369 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2570,Z6008,Z2570,Z2570⟩,⟨Z3633,Z6780,Z3633,Z3633⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5004 u14 14) u78 78),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u116 Z1860 116),(R Z5484 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6212,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3858,Z6893,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4354 u117 117),Z7210,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1282 u90 90),(R (R Z5134 u84 84) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5697 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z6440,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4826,Z7496,(R (R Z514 u3 3) u15 15)⟩,⟨(R u23 Z1555 23),(R Z5288 u117 117),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2347,Z5837,Z2347,Z2347⟩,⟨Z3424,Z6632,Z3424,Z3424⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z7741 u28 28),(R (R Z783 u8 8) u15 15)⟩,⟨Z1713,(R (R Z5397 u90 90) u114 114),Z1713,Z1713⟩,⟨(R u116 Z2645 116),Z6054,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3689,Z6807,Z3689,Z3689⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5031 u14 14) u78 78),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1923 u117 117),(R Z5517 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6276,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3880,Z6940,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,Z6956,(R u1 Z7 1)⟩,⟨Z1077,(R (R Z5037 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1931,Z5532,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6296,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z4426,Z7221,(R (R Z270 u5 5) u8 8)⟩,⟨Z1341,(R (R Z5142 u84 84) u114 114),Z1341,Z1341⟩,⟨Z2141,Z5709,Z2141,Z2141⟩,⟨(R u126 Z3199 126),(R Z6454 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z522,Z4837,(R Z7512 u28 28),Z522⟩,⟨(R u23 Z1564 23),(R Z5298 u114 114),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u62 Z2362 62),(R Z5848 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3437,Z6652,Z3437,Z3437⟩⟩,⟨⟨Z804,(R (R (R Z4951 u14 14) u78 78) u90 90),(R Z7751 u28 28),Z804⟩,⟨Z1726,(R (R Z5403 u90 90) u114 114),Z1726,Z1726⟩,⟨Z2655,Z6070,Z2655,Z2655⟩,⟨Z3703,Z6812,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4056 u14 14) u78 78),(R Z7043 u28 28),(R u65 Z32 65)⟩,⟨Z1114,(R Z5059 u84 84),Z1114,Z1114⟩,⟨Z1973,(R Z5575 u114 114),Z1973,Z1973⟩,⟨(R u121 Z2961 121),Z6332,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4716 u117 117),Z7273,(R u71 Z327 71)⟩,⟨Z1389,(R (R Z5174 u84 84) u117 117),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5738 u114 114),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3257,Z6498,Z3257,Z3257⟩⟩,⟨⟨Z577,Z4887,Z7547,Z577⟩,⟨(R Z1603 u87 87),(R Z5332 u90 90),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u107 Z2440 107),Z5956,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3515,Z6726,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4971 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5429,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨Z2741,Z6120,Z2741,Z2741⟩,⟨Z3756,(R Z6841 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4096 u14 14) u78 78),(R Z7118 u28 28),(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5080 u84 84) u90 90),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5626 u114 114),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z3033 57),Z6374,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4750 u14 14) u78 78),(R Z7413 u28 28),(R u1 Z389 1)⟩,⟨Z1458,(R (R Z5202 u90 90) u114 114),Z1458,Z1458⟩,⟨(R u108 Z2279 108),(R Z5770 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,(R Z6542 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z7596 u28 28),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1642,(R Z5353 u90 90),Z1642,Z1642⟩,⟨(R u108 Z2499 108),Z5986,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3591,Z6757,Z3591,Z3591⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4990 u14 14) u78 78),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u116 Z1847 116),(R Z5458 u114 114),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2836,Z6180,Z2836,Z2836⟩,⟨Z3803,Z6877,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z4248,Z7174,(R (R Z162 u3 3) u8 8)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5111 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u120 Z2075 120),Z5661,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6412 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z460,(R Z4798 u90 90),(R Z7448 u28 28),Z460⟩,⟨Z1495,(R Z5264 u117 117),Z1495,Z1495⟩,⟨Z2318,Z5821,Z2318,Z2318⟩,⟨Z3357,Z6590,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4932 u14 14) u78 78),(R Z7689 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R Z5376 u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6028,Z2585,Z2585⟩,⟨Z3645,Z6787,Z3645,Z3645⟩⟩,⟨⟨Z973,(R (R Z5010 u14 14) u78 78),Z973,Z973⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6232,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3863,Z6900,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u84 84),Z6963,(R u65 Z20 65)⟩,⟨Z1088,(R (R (R Z5042 u14 14) u78 78) u114 114),Z1088,Z1088⟩,⟨Z1936,Z5540,Z1936,Z1936⟩,⟨(R u121 Z2949 121),Z6304,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,(R Z4500 u117 117),Z7240,Z289⟩,⟨(R Z1363 u28 28),(R Z5150 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u44 44),(R Z5713 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3204 126),Z6466,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4847,Z7516,(R u107 Z538 107)⟩,⟨Z1580,(R Z5303 u117 117),Z1580,Z1580⟩,⟨Z2404,(R Z5856 u114 114),Z2404,Z2404⟩,⟨Z3445,Z6680,Z3445,Z3445⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4955 u14 14) u78 78),Z7771,(R Z808 u78 78)⟩,⟨Z1739,(R (R Z5408 u90 90) u117 117),Z1739,Z1739⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6082,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3712,Z6818,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4064 u14 14) u78 78),Z7054,(R u1 Z36 1)⟩,⟨Z1121,(R Z5065 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z5583 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6350,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4736 u14 14) u78 78),(R Z7310 u28 28),(R u71 Z361 71)⟩,⟨Z1393,(R (R Z5181 u84 84) u114 114),Z1393,Z1393⟩,⟨(R u107 Z2233 107),(R Z5743 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3261,Z6506,Z3261,Z3261⟩⟩,⟨⟨(R u108 Z582 108),(R Z4893 u114 114),Z7577,(R u108 Z582 108)⟩,⟨Z1614,(R Z5338 u90 90),Z1614,Z1614⟩,⟨Z2454,Z5964,Z2454,Z2454⟩,⟨Z3547,Z6740,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,Z5436,Z1792,Z1792⟩,⟨Z2772,(R Z6132 u28 28),Z2772,Z2772⟩,⟨Z3762,Z6848,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4106 u14 14) u78 78) u117 117),(R Z7128 u28 28),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2058,(R Z5632 u114 114),Z2058,Z2058⟩,⟨(R u121 Z3048 121),Z6380,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4756 u84 84),Z7418,(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R Z5207 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2284 108),(R (R Z5775 u114 114) u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3322,(R Z6552 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z641,(R (R (R Z4919 u14 14) u78 78) u84 84),Z7605,Z641⟩,⟨Z1650,(R Z5361 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2509 57),Z5994,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6763,Z3614,Z3614⟩⟩,⟨⟨Z917,(R (R Z4995 u14 14) u78 78),Z917,Z917⟩,⟨(R u108 Z1853 108),Z5465,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2856 120),Z6188,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3813,Z6886,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4284 u90 90),(R Z7192 u28 28),(R Z188 u84 84)⟩,⟨(R u57 Z1245 57),(R (R Z5123 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),(R Z5681 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6422,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4806,Z7463,(R Z488 u78 78)⟩,⟨Z1499,Z5272,Z1499,Z1499⟩,⟨Z2334,(R Z5826 u114 114),Z2334,Z2334⟩,⟨Z3375,Z6606,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4937 u14 14) u78 78) u90 90),Z7698,(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5381 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,Z6036,Z2633,Z2633⟩,⟨Z3658,Z6794,Z3658,Z3658⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5015 u14 14) u78 78) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1898,(R Z5498 u114 114),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6248,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3873,Z6912,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4022,Z6976,(R u65 Z24 65)⟩,⟨Z1103,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1103,Z1103⟩,⟨Z1951,(R Z5560 u114 114),Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z6311 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R Z4574 u117 117),(R Z7249 u28 28),Z296⟩,⟨Z1373,(R Z5156 u84 84),Z1373,Z1373⟩,⟨(R u108 Z2164 108),(R Z5726 u114 114),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3211,Z6472,Z3211,Z3211⟩⟩,⟨⟨Z548,Z4857,(R Z7524 u28 28),Z548⟩,⟨Z1586,(R Z5313 u90 90),Z1586,Z1586⟩,⟨Z2429,(R Z5865 u117 117),Z2429,Z2429⟩,⟨Z3470,Z6713,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4960 u14 14) u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5417 u90 90),Z1756,Z1756⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6100,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3735,Z6824,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4074 u14 14) u78 78),(R Z7085 u28 28),(R u1 Z40 1)⟩,⟨Z1126,(R (R Z5069 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z5603,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6358,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4740 u14 14) u78 78),Z7378,(R u71 Z365 71)⟩,⟨Z1439,(R Z5192 u84 84),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5752,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3293 126),Z6514,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4904 u14 14) u78 78) u84 84),Z7582,(R u108 Z588 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5972,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3568,Z6748,Z3568,Z3568⟩⟩,⟨⟨Z873,(R (R Z4980 u14 14) u78 78),Z873,Z873⟩,⟨Z1819,Z5442,Z1819,Z1819⟩,⟨(R u62 Z2789 62),Z6142,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3776,Z6856,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4118 u14 14) u78 78),(R Z7134 u28 28),Z87⟩,⟨(R u23 Z1184 23),(R Z5091 u84 84),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u120 Z2064 120),(R (R Z5639 u114 114) u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6392,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4768 u90 90),Z7428,(R u65 Z424 65)⟩,⟨Z1475,Z5220,Z1475,Z1475⟩,⟨(R u108 Z2294 108),Z5781,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3333,(R Z6568 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4923 u14 14) u78 78),(R Z7633 u28 28),(R Z649 u78 78)⟩,⟨Z1656,(R Z5366 u90 90),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z6002,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z6773,Z3619,Z3619⟩⟩,⟨⟨(R u23 Z928 23),(R (R Z5000 u14 14) u78 78),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1857,Z5471,Z1857,Z1857⟩,⟨(R (R Z2877 u87 87) u117 117),Z6200,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3835,Z6890,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4306 u90 90),Z7203,(R Z192 u84 84)⟩,⟨(R u121 Z1277 121),(R Z5128 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5691,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6430,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4820 u114 114),(R Z7491 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5285,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2344 u110 110),Z5831,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3413,Z6620,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z7734 u28 28),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨(R u65 Z1704 65),(R (R Z5393 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),Z6046,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3672,Z6800,Z3672,Z3672⟩⟩,⟨⟨(R u23 Z1034 23),(R (R Z5020 u14 14) u78 78),(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨(R Z1920 u117 117),Z5511,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2937 57),Z6264,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3877,Z6933,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R Z6995 u28 28),(R u65 Z28 65)⟩,⟨Z1108,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1108,Z1108⟩,⟨Z1963,(R Z5566 u114 114),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z6322,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4648,(R Z7256 u28 28),(R u71 Z320 71)⟩,⟨Z1381,(R (R Z5168 u84 84) u117 117),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5732 u114 114),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3234 u64 64),Z6490,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4879 u117 117),(R Z7530 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨Z1595,(R Z5322 u90 90),Z1595,Z1595⟩,⟨Z2435,Z5898,Z2435,Z2435⟩,⟨Z3503,Z6720,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4966 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u114 114),Z5423,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2729,Z6110,Z2729,Z2729⟩,⟨Z3749,Z6832,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4082 u14 14) u78 78),Z7101,(R u1 Z44 1)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5074 u84 84) u90 90),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u71 Z2022 71),(R Z5611 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z6364 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4745 u14 14) u78 78) u114 114),Z7404,(R u71 Z369 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5197 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5766,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6532,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u108 Z592 108),(R (R (R Z4908 u14 14) u78 78) u84 84),(R Z7590 u28 28),(R u108 Z592 108)⟩,⟨Z1637,(R (R Z5348 u90 90) u117 117),Z1637,Z1637⟩,⟨(R u108 Z2487 108),Z5978,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3574,Z6752,Z3574,Z3574⟩⟩,⟨⟨Z882,(R (R (R Z4985 u14 14) u78 78) u114 114),Z882,Z882⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5450 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6172,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3783,Z6862,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4150 u84 84),Z7147,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R Z5103 u84 84),Z1222,Z1222⟩,⟨Z2071,(R Z5648 u117 117),Z2071,Z2071⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6404,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z436,(R Z4792 u90 90),(R Z7444 u28 28),Z436⟩,⟨Z1484,(R Z5241 u114 114),Z1484,Z1484⟩,⟨Z2308,Z5788,Z2308,Z2308⟩,⟨Z3351,Z6576,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4927 u14 14) u78 78),Z7654,(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z5371 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z6010,Z2579,Z2579⟩,⟨Z3635,Z6782,Z3635,Z3635⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5005 u14 14) u78 78),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5486,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6214,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3859,Z6894,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,Z7216,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5136 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5698 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3191 62),Z6446,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z4828,Z7501,(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1557,Z5290,Z1557,Z1557⟩,⟨(R u62 Z2351 62),(R (R Z5839 u114 114) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6634,Z3425,Z3425⟩⟩,⟨⟨Z790,(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114),(R Z7742 u28 28),Z790⟩,⟨Z1714,(R Z5398 u90 90),Z1714,Z1714⟩,⟨(R u116 Z2646 116),Z6058,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3690,(R Z6808 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5032 u14 14) u78 78) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6284,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,Z6946,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3886,Z6958,(R u1 Z16 1)⟩,⟨Z1079,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1079,Z1079⟩,⟨Z1933,Z5534,Z1933,Z1933⟩,⟨(R u57 Z2946 57),Z6298,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R Z4446 u114 114),Z7222,(R (R (R Z271 u5 5) u8 8) u14 14)⟩,⟨Z1353,(R Z5143 u84 84),Z1353,Z1353⟩,⟨Z2143,Z5710,Z2143,Z2143⟩,⟨(R u126 Z3200 126),(R Z6456 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4838,Z7513,(R u107 Z523 107)⟩,⟨Z1566,(R (R Z5299 u114 114) u117 117),Z1566,Z1566⟩,⟨(R u62 Z2365 62),(R Z5849 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,Z6656,Z3439,Z3439⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4952 u14 14) u78 78),(R Z7753 u28 28),(R Z805 u78 78)⟩,⟨Z1729,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1729,Z1729⟩,⟨Z2658,Z6074,Z2658,Z2658⟩,⟨Z3707,Z6813,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7046,(R u65 Z33 65)⟩,⟨Z1116,(R Z5060 u84 84),Z1116,Z1116⟩,⟨(R Z1974 u110 110),(R Z5576 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),Z6340,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4733 u14 14) u78 78) u84 84),Z7293,(R u71 Z329 71)⟩,⟨Z1390,(R Z5176 u84 84),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5739 u114 114) u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3258,Z6500,Z3258,Z3258⟩⟩,⟨⟨(R u108 Z579 108),Z4888,Z7558,(R u108 Z579 108)⟩,⟨(R Z1604 u87 87),(R Z5333 u90 90),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u107 Z2444 107),Z5958,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3528,Z6735,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4972 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5432,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2743,Z6122,Z2743,Z2743⟩,⟨Z3757,(R Z6843 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4098 u14 14) u78 78) u114 114),Z7121,(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5081 u84 84) u90 90),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5628 u117 117),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u121 Z3045 121),Z6375,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4751 u84 84),Z7415,(R u1 Z392 1)⟩,⟨Z1461,(R Z5203 u90 90),Z1461,Z1461⟩,⟨(R u108 Z2281 108),Z5772,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3319,(R Z6544 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z4914 u14 14) u78 78) u84 84),Z7598,(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1643,(R (R Z5357 u90 90) u114 114),Z1643,Z1643⟩,⟨Z2500,Z5988,Z2500,Z2500⟩,⟨Z3593,Z6758,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4991 u14 14) u78 78),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u108 Z1849 108),(R Z5460 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u23 Z2838 23),Z6182,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z3805,Z6882,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4256 u90 90),Z7176,(R (R Z163 u3 3) u8 8)⟩,⟨Z1235,(R Z5113 u84 84),Z1235,Z1235⟩,⟨(R u120 Z2076 120),(R Z5666 u114 114),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u108 Z3116 108),Z6414,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z461 u14 14),Z4799,(R Z7450 u28 28),(R Z461 u14 14)⟩,⟨Z1496,Z5266,Z1496,Z1496⟩,⟨Z2319,Z5822,Z2319,Z2319⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z7690 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5377 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),Z6030,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3647,Z6788,Z3647,Z3647⟩⟩,⟨⟨Z976,(R (R Z5011 u14 14) u78 78),Z976,Z976⟩,⟨Z1879,(R Z5494 u114 114),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6236,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3864,Z6903,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,Z6964,(R u65 Z21 65)⟩,⟨Z1095,(R (R (R (R Z5043 u14 14) u78 78) u114 114) u117 117),Z1095,Z1095⟩,⟨Z1937,(R Z5545 u114 114),Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6308,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z292,Z4548,Z7241,Z292⟩,⟨(R Z1364 u28 28),(R (R Z5151 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2160 u44 44),Z5715,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3206 126),Z6468,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z540,Z4849,Z7517,Z540⟩,⟨Z1582,(R Z5308 u117 117),Z1582,Z1582⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R Z5858 u114 114) u117 117),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z3446,Z6686,Z3446,Z3446⟩⟩,⟨⟨Z809,(R (R Z4956 u14 14) u78 78),Z7777,Z809⟩,⟨Z1743,(R Z5410 u90 90),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6090,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3713,(R Z6819 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4068 u14 14) u78 78),Z7056,(R u1 Z37 1)⟩,⟨Z1123,(R Z5066 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2010 71),Z5586,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6352,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4737 u14 14) u78 78),(R Z7322 u28 28),(R u71 Z362 71)⟩,⟨Z1426,(R (R Z5182 u84 84) u114 114),Z1426,Z1426⟩,⟨(R u107 Z2241 107),Z5746,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3263,Z6508,Z3263,Z3263⟩⟩,⟨⟨(R u108 Z585 108),(R Z4894 u117 117),(R Z7578 u28 28),(R u108 Z585 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5339 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z5966,Z2458,Z2458⟩,⟨Z3563,Z6741,Z3563,Z3563⟩⟩,⟨⟨Z859,(R (R Z4977 u14 14) u78 78),Z859,Z859⟩,⟨(R u107 Z1808 107),(R Z5437 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2777 62),Z6134,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,Z6849,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7129 u28 28),(R u65 Z69 65)⟩,⟨(R u23 Z1151 23),(R (R Z5086 u84 84) u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u120 Z2059 120),Z5636,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3055 121),Z6382,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4758 u84 84),(R Z7424 u28 28),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),Z5211,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2285 108),(R Z5777 u114 114),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3323,(R Z6558 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z644,(R (R (R Z4920 u14 14) u78 78) u84 84),Z7611,Z644⟩,⟨Z1653,(R Z5362 u90 90),Z1653,Z1653⟩,⟨(R u57 Z2512 57),Z5996,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z6764,Z3615,Z3615⟩⟩,⟨⟨(R u23 Z918 23),(R (R (R Z4996 u14 14) u78 78) u114 114),(R u23 Z918 23),(R u23 Z918 23)⟩,⟨(R u116 Z1854 116),(R Z5467 u114 114),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2857 120),Z6192,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3823,Z6887,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z189,(R Z4286 u90 90),Z7195,Z189⟩,⟨(R u57 Z1248 57),(R Z5125 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2105 u43 43),(R Z5683 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6424,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4809 u117 117),Z7467,(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),(R Z5273 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z5827 u114 114),Z2336,Z2336⟩,⟨Z3376,Z6610,Z3376,Z3376⟩⟩,⟨⟨Z754,(R (R (R Z4938 u14 14) u78 78) u90 90),Z7705,Z754⟩,⟨(R u65 Z1700 65),(R Z5390 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z6040,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R Z6796 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z1023,(R (R Z5016 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1899,(R Z5504 u117 117),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6252,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3874,Z6916,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u114 114),Z6985,(R u65 Z25 65)⟩,⟨Z1104,(R (R Z5049 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1954,Z5561,Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R Z6312 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4582,(R Z7250 u28 28),(R Z297 u78 78)⟩,⟨Z1375,(R Z5165 u84 84),Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R Z5728 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3231,Z6474,Z3231,Z3231⟩⟩,⟨⟨Z551,Z4863,(R Z7525 u28 28),Z551⟩,⟨Z1589,(R Z5316 u90 90),Z1589,Z1589⟩,⟨Z2430,(R Z5871 u117 117),Z2430,Z2430⟩,⟨Z3471,Z6714,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u114 114),Z5419,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2722,Z6102,Z2722,Z2722⟩,⟨Z3737,(R Z6829 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4076 u14 14) u78 78),Z7096,(R u1 Z41 1)⟩,⟨Z1127,(R Z5071 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6360,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4741 u14 14) u78 78),Z7398,(R u71 Z366 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5193 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5761,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3294 126),Z6516,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z589,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z7583,Z589⟩,⟨Z1633,(R Z5344 u90 90),Z1633,Z1633⟩,⟨(R (R Z2477 u44 44) u64 64),Z5974,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3569,Z6749,Z3569,Z3569⟩⟩,⟨⟨Z875,(R (R Z4981 u14 14) u78 78),Z875,Z875⟩,⟨Z1822,Z5446,Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z6150,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3778,Z6857,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4120 u14 14) u78 78),(R Z7136 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 Z1187 23),(R (R Z5096 u84 84) u114 114),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨Z2067,(R Z5641 u114 114),Z2067,Z2067⟩,⟨(R u121 Z3059 121),Z6398,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4778 u114 114),(R Z7434 u28 28),(R u65 Z427 65)⟩,⟨Z1476,(R Z5229 u114 114),Z1476,Z1476⟩,⟨Z2295,Z5782,Z2295,Z2295⟩,⟨Z3337,Z6570,Z3337,Z3337⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4924 u14 14) u78 78),Z7637,(R Z650 u78 78)⟩,⟨Z1657,(R (R Z5367 u90 90) u114 114),Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z6004,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z6778,Z3620,Z3620⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5001 u14 14) u78 78),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5481,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6202,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3837,(R Z6891 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4330,Z7204,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5132 u84 84) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z5693 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6432,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4822 u117 117),Z7493,Z493⟩,⟨Z1553,(R Z5286 u114 114),Z1553,Z1553⟩,⟨(R Z2345 u110 110),(R Z5833 u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3415,Z6626,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z7736 u28 28),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1706,(R Z5395 u90 90),Z1706,Z1706⟩,⟨(R u116 Z2643 116),Z6050,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3675,Z6801,Z3675,Z3675⟩⟩,⟨⟨(R u23 Z1038 23),(R (R Z5029 u14 14) u78 78),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R Z1921 u117 117),Z5513,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2938 57),Z6266,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,(R Z6936 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R Z6996 u28 28),(R u65 Z29 65)⟩,⟨Z1110,(R (R Z5056 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1969,(R Z5568 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2958 121),Z6324,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4650 u114 114),Z7257,(R u71 Z322 71)⟩,⟨Z1384,(R Z5170 u84 84),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5734 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3235 u64 64),Z6492,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z573,Z4881,Z7539,Z573⟩,⟨Z1598,(R (R Z5323 u90 90) u117 117),Z1598,Z1598⟩,⟨Z2437,Z5910,Z2437,Z2437⟩,⟨Z3505,Z6723,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4967 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),Z5424,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2732,Z6112,Z2732,Z2732⟩,⟨Z3750,Z6834,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4084 u14 14) u78 78),Z7102,(R u1 Z45 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5075 u84 84) u90 90),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u71 Z2023 71),Z5612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6366,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4746 u14 14) u78 78),Z7406,(R u71 Z370 71)⟩,⟨(R Z1445 u84 84),(R Z5198 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5767,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6534 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z593,(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z7591 u28 28),Z593⟩,⟨Z1638,(R Z5350 u90 90),Z1638,Z1638⟩,⟨Z2489,Z5980,Z2489,Z2489⟩,⟨Z3575,Z6753,Z3575,Z3575⟩⟩,⟨⟨Z884,(R (R Z4986 u14 14) u78 78),Z884,Z884⟩,⟨(R (R Z1844 u44 44) u52 52),Z5452,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6174,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3786,Z6863,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4168 u84 84) u114 114),Z7153,Z141⟩,⟨(R u120 Z1223 120),(R Z5104 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2072 120),(R Z5649 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6406,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4793 u90 90) u114 114),(R Z7445 u28 28),Z440⟩,⟨Z1485,(R Z5243 u117 117),Z1485,Z1485⟩,⟨Z2310,(R Z5817 u114 114),Z2310,Z2310⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4929 u14 14) u78 78),Z7661,(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5372 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),Z6012,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3641,(R Z6783 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5006 u14 14) u78 78) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1862 108),Z5487,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6216,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3860,Z6895,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z247,Z4396,(R Z7217 u28 28),Z247⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5137 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R Z5703 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6448,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z4831,(R Z7502 u28 28),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R u23 Z1558 23),(R Z5292 u114 114),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u62 Z2354 62),(R Z5841 u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6636,Z3427,Z3427⟩⟩,⟨⟨Z794,(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z7743 u28 28),Z794⟩,⟨Z1715,(R (R Z5399 u90 90) u117 117),Z1715,Z1715⟩,⟨(R u116 Z2647 116),Z6060,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3691,Z6809,Z3691,Z3691⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z5034 u14 14) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1925,Z5525,Z1925,Z1925⟩,⟨(R u57 Z2942 57),Z6292,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3882,Z6948,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39983 ok39983)
