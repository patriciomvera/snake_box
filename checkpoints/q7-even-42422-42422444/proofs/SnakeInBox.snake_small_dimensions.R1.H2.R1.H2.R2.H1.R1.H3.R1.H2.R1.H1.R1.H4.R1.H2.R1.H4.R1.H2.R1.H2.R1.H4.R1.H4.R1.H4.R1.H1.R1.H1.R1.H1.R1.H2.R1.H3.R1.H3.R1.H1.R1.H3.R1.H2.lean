import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36355 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391811) (lf 12349390886) (lf 90117)) (node (lf 6509830175) (lf 1053967666459263076) (lf 6509830175) (lf 6509830175)) (node (lf 125907571876035) (lf 1026922976333267002) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600452128) (lf 16443179096) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 684626317392527492) (lf 3539321) (lf 13288276038) (lf 684626317392527492)) (node (lf 1333091880732508196) (lf 8043681219631762702360) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314784459) (lf 1035951066443415616) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261412394) (lf 936849886690279432) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14026940557) (lf 1008906381418037302) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 1117002666804314152) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 8634085149367948017748) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13651140118577370775602) (lf 828744804740546580) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10330573015638421454868) (lf 1035937874786959432) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105016045559987) (lf 9150566939844758159404) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210304249880) (lf 1103490770289606676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293455) (lf 7231889373497756303386) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3391829) (lf 11409227818) (lf 1335431)) (node (lf 2886000675) (lf 83567179005976) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 8486421110491804434490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 16443326538) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 837753102903230488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 8634031073187070640152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 8265096218100487585864) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 111059801817096) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 954865384912748602) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1026943867054456872) (lf 483379) (lf 483379)) (node (lf 8265082710607389065360) (lf 9150621008329054142554) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 25233924214) (lf 93468420816916) (lf 25233924214) (lf 25233924214))) (node (node (lf 828746454143238280) (lf 1117004865827602443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356244535) (lf 900819985864589366) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 134700241453078) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 108861986488346) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 936856486981271620) (lf 4630618117)) (node (lf 6778331173) (lf 8264916047727113371672) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453701) (lf 9150593969139103825978) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134568224772871192612) (lf 5534689829625983565832) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 385031) (lf 123154362794024) (lf 385031) (lf 385031)) (node (lf 103915728511147) (lf 918828887084204072) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 9150611991234194735176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958123) (lf 6493947545257412608012) (lf 1958123) (lf 1958123))) (node (node (lf 954846693886673028) (lf 112159514787904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 20669825044) (lf 9150422824656682041388) (lf 20669825044) (lf 20669825044)) (node (lf 51133264076821) (lf 1103475376321282056) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941693) (lf 7305604289999667413014) (lf 1941693) (lf 1941693))) (node (node (lf 2214813717) (lf 1053958870366240852) (lf 2214813717) (lf 2214813717)) (node (lf 175926223028272) (lf 8043699250522946633782) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 1103489671583268896) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 12349341728) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3441003) (lf 7674755366246876266558) (lf 319495)) (node (lf 56628540137507) (lf 7822257240352062128152) (lf 56628540137507) (lf 56628540137507)) (node (lf 936859236700815496) (lf 1026932871938015296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13208400238163494748198) (lf 828750301493461000) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695903) (lf 1053936877918584843) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 954865381221548072) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 8486511192379956658252) (lf 14027448523) (lf 14027448523)) (node (lf 15906513073) (lf 7305703363693911605260) (lf 15906513073) (lf 15906513073))) (node (node (lf 12282175639) (lf 136348770959424) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 9150485875051465343020) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14966907031) (lf 1103492968776024076) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 122055857782806) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 1026943869403299936) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 9150566945342316298294) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 16443015204) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 7305703376888051138596) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 108862791794726) (lf 286731)) (node (lf 6510092321) (lf 1053968763756265483) (lf 6510092321) (lf 6510092321)) (node (lf 117111747322053) (lf 7527172404258653405242) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 134702925807678) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 900803498022609030) (lf 3391869) (lf 13556711498) (lf 900803498022609030)) (node (lf 58827831877675) (lf 8633977029991542095896) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 1053967664244621376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 7231979435594699227144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 1053942377423388726) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1053954470104891432) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 9150611997831264501844) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 954875276826345483) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399583387) (lf 9150593961442522431532) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 1103503964429336596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 93468823470106) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3539285) (lf 104465416306736) (lf 1597579)) (node (lf 15235063971) (lf 981868287690604568) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 8412670162993851039802) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772475619) (lf 16443375696) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 954846693215076376) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 8634058094784834912280) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9150539933640156676168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726117) (lf 122054918258696) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 1026922976333217803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 1117018059967332392) (lf 3959840803) (lf 3959840803)) (node (lf 12470404363979179180050) (lf 9150612004428334268512) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712106168) (lf 12349243412) (lf 16712106168) (lf 16712106168))) (node (node (lf 3959676955) (lf 1008922871206674439) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 1026920777310011446) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 1103475377529241626) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 10335485978) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 936859785516154954) (lf 10000343173)) (node (lf 125905692565667) (lf 7379517368183718068248) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 9150639005135377612858) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497435301) (lf 81372987424776) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187979) (lf 126453166161960) (lf 1187979) (lf 1187979)) (node (lf 103915460059277) (lf 1026915279751708712) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 8043735291414593568844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055))) (node (node (lf 30238247673875) (lf 116557561364544) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 1008900880973955116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544200348022960848916) (lf 1103492968507588616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1949918) (lf 720658409657204758) (lf 1949918) (lf 1949918))) (node (node (lf 2214764557) (lf 1117009265149542484) (lf 2214764557) (lf 2214764557)) (node (lf 1597507) (lf 8633995060882726027318) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1103503965234642976) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 891800693055733792) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3285391) (lf 7674737355146901635140) (lf 1368199)) (node (lf 100617059360931) (lf 8486340027006813945880) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362699776136) (lf 981901273039798336) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407143297191) (lf 87970057289736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 109955995140136) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 8634103159368411021388) (lf 13893198023) (lf 13893198023)) (node (lf 15973613744) (lf 909828289194442764) (lf 15973613744) (lf 15973613744))) (node (node (lf 6715326495144419672198) (lf 954873077803057159) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416630936) (lf 8633995055385167888428) (lf 12416630936) (lf 12416630936)) (node (lf 14899789974) (lf 16442818572) (lf 14899789974) (lf 14899789974)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 1035951068926492768) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 9150593966940080570422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 16443031590) (lf 14967070879) (lf 14967070879)) (node (lf 3506491) (lf 12349374500) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3391821) (lf 7305703380186586021930) (lf 548899)) (node (lf 123705863905425) (lf 1117019159478976523) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907571875973) (lf 8412616119798322495546) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709957996704) (lf 16443277380) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 352267) (lf 3506557) (lf 130855843250256) (lf 352267)) (node (lf 102816082665643) (lf 8265060162915189489688) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 7822338331533634011208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690218) (lf 7305793433487435923464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1543675923) (lf 102263641604154) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 1026937269984591912) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 8412724223781565628506) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 828750302298767380) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462601) (lf 1008918473160097803) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221098) (lf 9150620983040286703660) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584816600607743361050) (lf 1103469879702585366) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490073) (lf 936849887898239002) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 111062486171696) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1053925882802274328) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 8265123232001670463546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442787) (lf 1007704) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828891648401546) (lf 1116976279532273688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055082509) (lf 8634085116382599184408) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 8634058121173113978952) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 7231790286609372577804) (lf 1941709) (lf 1941709))) (node (node (lf 5704458261) (lf 1035930178205564986) (lf 5704458261) (lf 5704458261)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 107762072190996) (lf 1007725) (lf 1007725))) (node (node (lf 120407194820755) (lf 1026937269984591879) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 7822320307239519846454) (lf 105015911309471) (lf 105015911309471)) (node (lf 761947) (lf 134700509888538) (lf 761947) (lf 761947)) (node (lf 3260711) (lf 91270202834976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 14899675230) (lf 11074117765)) (node (lf 1026915284114751620) (lf 8264961083723387158552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1008916274136809536) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074083391570215076) (lf 7305586267904576503816) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 819749699509993516) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 954863182198259752) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 8634031101774372962380) (lf 6376005711) (lf 6376005711)) (node (lf 16040943847) (lf 7010483400919983849484) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256632912558071889926) (lf 125353386082368) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 1116987273641459756) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 1103463281961631756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 15973728446) (lf 909828289865531414) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279072873453092876) (lf 1035947770123173978) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 134702523777060) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 10738139168) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 111063828348996) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 918817891968090136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1053958868151468096) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857387475110) (lf 7305658325498614562824) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 3288473609) (lf 918834384642424839) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 125351036977192) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 9150639015030982262860) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7453340366678639755276) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 981894679258415176) (lf 48929945346069) (lf 48929945346069)) (node (lf 136351858475160) (lf 8412670155297269645356) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332377) (lf 1103469879568367636) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 7305649328194964455450) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 1117015861950873696) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 8634112154473037873206) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826975) (lf 16443064362) (lf 1826975) (lf 1826975)) (node (lf 3309887) (lf 114360215797796) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7674737340853250474026) (lf 1204357)) (node (lf 1008894837821472912) (lf 1117021359777448042) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 7822338323837052616762) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 16443293766) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 123154362793995) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 8043735262827291246616) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710789) (lf 8486421118188385828936) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 7453376393276635529224) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 918836583665713159) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1008926169741606952) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 8486529214475047567450) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349897) (lf 1035940073810214988) (lf 101715631349897) (lf 101715631349897)) (node (lf 855786745484361882) (lf 7822257256844736544822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 134702523662358) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 107762474844186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 909831590682116158) (lf 2483101701)) (node (lf 2751766563) (lf 7379472332187444281368) (lf 2751766563) (lf 2751766563)) (node (lf 13893165251) (lf 9150566947541339553850) (lf 13893165251) (lf 13893165251)) (node (lf 59930162274341) (lf 5682227753418909384712) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 647185) (lf 9060220968) (lf 647185) (lf 647185)) (node (lf 11068532859376786292772) (lf 9150620972045170425880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 8634085142770878251080) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 5682272791614206427148) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 1116994970222805003) (lf 117108257235091) (lf 117108257235091)) (node (lf 3422855189) (lf 9150404810258172526636) (lf 3422855189) (lf 3422855189)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 114359142055956) (lf 2007277) (lf 2007277))) (node (node (lf 981871590588432522) (lf 1035944471588290644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819292335) (lf 8486403093894271664182) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1103475377931894816) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 891813892027105312) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 7453376422963449479230) (lf 13221798021)) (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1117002666804314176) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808136231) (lf 6125012661583527231496) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 1008900883591462956) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 1116992771199516712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 8486484170782192386124) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 90169349013516) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615582834835) (lf 126453166161984) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 8265042159511796252716) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 1103472078054785036) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 1117012562409111559) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 8265123229802647207990) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 1103492970386636836) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 122058944790596) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1053925882802470936) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 1035947767908483136) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930564976683) (lf 7305703361494888349704) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 981894675969933352) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 8634058127770183745620) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 111060070252556) (lf 1007667) (lf 1007667))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 8265123224305089069100) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 1103475377126588436) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7305658335394219212826) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 1035953265466703883) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 918836583665762362) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 134703329247300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 828759099599880230) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 855775194571587622) (lf 155653)) (node (lf 4362346521) (lf 1117018060974129252) (lf 4362346521) (lf 4362346521)) (node (lf 117111747289283) (lf 1035930175722225722) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 2007224) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 122059079008326) (lf 7379382255801213173892)) (node (lf 1333091880732491784) (lf 8265042148516679974936) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410416439491) (lf 1053965465221333056) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 101164197281800) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715081) (lf 1026920779927552054) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 954875276826345512) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632368042000) (lf 9150593983432754987092) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007267) (lf 675621313871790100) (lf 2007267) (lf 2007267))) (node (node (lf 10330573015638421454856) (lf 1053952273028038728) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105016045559979) (lf 8412724198492798189612) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900407449987383320) (lf 1103492969312894996) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162391) (lf 7305676349792728727578) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3424597) (lf 909828291610361904) (lf 1597575)) (node (lf 11208532131) (lf 900803493189976088) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 9150503897146556252218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 1103512764146368586) (lf 15772459235) (lf 15772459235))) (node (node (lf 95117487743109) (lf 900803497418096664) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695816810634) (lf 9150539907251877609496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 59928820162573) (lf 8412670170690432434248) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 936823495189987336) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 981886982677020730) (lf 12013723795) (lf 12013723795)) (node (lf 417827) (lf 1035951066443415592) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 9150639022727563657306) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 96766955749396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828750302635278472) (lf 1117004867103031372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356244527) (lf 918834384642506806) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253801626) (lf 16442900502) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 7674755346455666966554) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 13154844740) (lf 2483200005)) (node (lf 6778363941) (lf 8412490000317058220056) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 8634103149472806371386) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603340847750348836) (lf 5903624711100845686792) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 385055) (lf 125353386082344) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 954857684640038952) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 8634112164368642523208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943823) (lf 828747003226963980) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558232961156) (lf 116553870213127) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 900814488306450476) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 134702523547656) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 7453178242589612261398) (lf 1810621) (lf 1810621))) (node (node (lf 2214813709) (lf 1117009263874179079) (lf 2214813709) (lf 2214813709)) (node (lf 175926223028256) (lf 8265060179407863906358) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853197) (lf 1103492970118201376) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 104464342564896) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3457387) (lf 111063425695806) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8043618169236979400728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936859236700815496) (lf 1035940071326974016) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143526599) (lf 7305631303900850290696) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 1053936880133685292) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 981886979388424232) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8634085144969901506636) (lf 14027448519) (lf 14027448519)) (node (lf 15973843152) (lf 96766418878476) (lf 15973843152) (lf 15973843152))) (node (node (lf 100615985488019) (lf 918844280247222279) (lf 100615985488019) (lf 100615985488019)) (node (lf 855785096552431766) (lf 7822338316140471222316) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14899888326) (lf 1103496267310956556) (lf 14899888326) (lf 14899888326)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1026943869671735392) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 1103512761596231716) (lf 15101321375) (lf 15101321375)) (node (lf 3359035) (lf 96768029491236) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 114360350015526) (lf 548875)) (node (lf 53330676293657) (lf 1053968765970890854) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 7822320309438543102010) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095056) (lf 16443228222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1138699) (lf 3416479) (lf 122059347443786) (lf 1138699)) (node (lf 58827831861283) (lf 9150485864056349065240) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634004080183119200394) (lf 1117018059967332416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 7305766411889671651336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 1053942375476805643) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 1117004865827602472) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 8634112170965712289876) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 693635712381304852) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 954875280517398604) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276715) (lf 8486529189186280128556) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961290) (lf 16442884116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 7453277323980437848090) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3178841) (lf 7453376415266868084784) (lf 1335443)) (node (lf 11476983971) (lf 1008889885857480728) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 8486457139288823463994) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007363) (lf 1103512764549021776) (lf 15504007363) (lf 15504007363))) (node (node (lf 774698310208405636) (lf 1008889888475185176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 9150566928849641881624) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 8265123239698251857992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726093) (lf 130851011411976) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 1026922978950807610) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 1117019159478976552) (lf 3959840787) (lf 3959840787)) (node (lf 1745107) (lf 8634112177562782056544) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 104463537258516) (lf 1007723) (lf 1007723))) (node (node (lf 6107160603) (lf 1008922873824018516) (lf 6107160603) (lf 6107160603)) (node (lf 11732417495893667069982) (lf 1053942375476887606) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321755) (lf 134702523695130) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 828752502127362080) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 13557497930) (lf 11074084997)) (node (lf 125905692565637) (lf 7527091320773662916632) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 918844280247222336) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008066820260036) (lf 5903633718300100444168) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187975) (lf 128651921014824) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1116987273641295912) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 693631314334793740) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 119856096297024) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 1026915279751872556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544200349672429617172) (lf 1103496267042521096) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1949886) (lf 87970996813846) (lf 1949886) (lf 1949886))) (node (node (lf 1279039888104259596) (lf 1008926172627337306) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 1008927827197329612) (lf 16442982432) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178801) (lf 108862389141536) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3482023) (lf 891820484265033796) (lf 1630343)) (node (lf 127005875298467) (lf 8633913979596758794264) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1008922871206674496) (lf 1663051) (lf 1663051)) (node (lf 130857387704518) (lf 828752500516749320) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3288473613) (lf 100064618348598) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 112155286831144) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 15839396016) (lf 936849886958714892) (lf 15839396016) (lf 15839396016))) (node (node (lf 1253401) (lf 954873081225707592) (lf 1253401) (lf 1253401)) (node (lf 16644513974) (lf 9150503889449974857772) (lf 16644513974) (lf 16644513974)) (node (lf 122059885166742) (lf 1103512759985618956) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 1053965467167572064) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 8486529194683838267446) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1103489672254357546) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 107763145932836) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 96768432144426) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 1117019160754192486) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377247941) (lf 8486403096093294919738) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709823778976) (lf 1103512763743715396) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 614411) (lf 3539325) (lf 14898937944) (lf 614411)) (node (lf 129204361732267) (lf 8412634115505134338072) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 8043699260418551283784) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 7674728314962298044424) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 102263910039610) (lf 1812127763) (lf 1812127763)) (node (lf 35737416572945) (lf 1035944469373550632) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206733) (lf 8486511200076538052698) (lf 15101206733) (lf 15101206733)) (node (lf 2007269) (lf 7010483405318030360596) (lf 2007269) (lf 2007269))) (node (node (lf 88520954912905) (lf 1008918476045942860) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295844221082) (lf 9150638997438796218412) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 1103472078725873686) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 101165405241370) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3391835) (lf 114361021104176) (lf 1089541)) (node (lf 15235113123) (lf 1116976278524985368) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 8412697184591615311930) (lf 13490512067) (lf 13490512067)) (node (lf 8634112179769926238370) (lf 134706147213400) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828891447050372) (lf 1116976279800709144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416805) (lf 9150593950447406153752) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 9150566955237920948296) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 7453151215494289850380) (lf 1941677) (lf 1941677))) (node (node (lf 5704458261) (lf 1053944574500093963) (lf 5704458261) (lf 5704458261)) (node (lf 12550824099) (lf 8264961094718503436332) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 9150639028225121796196) (lf 1794259) (lf 1794259)) (node (lf 1007709) (lf 108861583835156) (lf 1007709) (lf 1007709))) (node (node (lf 120409073901723) (lf 1026937272333533268) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 8043681236124437119030) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 16442933274) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 96767761055776) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 15973417070) (lf 13221601413)) (node (lf 125355399856260) (lf 8412535036313332006936) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852041) (lf 1026930672914726976) (lf 48933703852041) (lf 48933703852041)) (node (lf 1099008066820014244) (lf 7674521149379438624776) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302667) (lf 94567328645164) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 1008906378532012072) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7305631306099873546252) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256632915856673923078) (lf 125353654517824) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091735) (lf 7527172396562072010796) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 1103464381473275916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 101165136805910) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873855746060) (lf 1035947767908483083) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 5570617411) (lf 8486457137089800208438) (lf 5570617411) (lf 5570617411)) (node (lf 1576312652513787934) (lf 1103486373316771876) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391797) (lf 122056528871456) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 936856480538820676) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 954846689523925016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1117009263874179136) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071983720075411622) (lf 91268592222216) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957257) (lf 918834384642424843) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 136347495432232) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 8265123246295321624660) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7674701295563557027852) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 1008916276754251848) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644513944) (lf 8486457131592242069548) (lf 16644513944) (lf 16644513944)) (node (lf 66526426865737) (lf 720657312494387220) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 1117015860944044043) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 9150620988537844842550) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 16443113520) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 11006574628) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 108863060230186) (lf 1335429)) (node (lf 123156108083344) (lf 774702701744554008) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172896167502018) (lf 8043699252721969889338) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806339) (lf 1103496271471706186) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 126452897726475) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 8265096191712208519192) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8633995070778330677320) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 7674737322161552801800) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403094675) (lf 918836587625283642) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1026940568519524392) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 8634103167064992415834) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 90169885884436) (lf 7986798647) (lf 7986798647))) (node (node (lf 6789122479188201341064) (lf 1053954470104891403) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107373) (lf 8264979114614571089974) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1103489670912180246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 7453376403172240179226) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 12752191550) (lf 4630585349)) (node (lf 6778298403) (lf 7527046284777389129752) (lf 6778298403) (lf 6778298403)) (node (lf 15503777987) (lf 8412724206189379584058) (lf 15503777987) (lf 15503777987)) (node (lf 1603340847750594628) (lf 5903588682303826657288) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 253963) (lf 109960223064104) (lf 253963) (lf 253963)) (node (lf 11068532857727317475340) (lf 9150638986443679940632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301325) (lf 9150593976835685220424) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 7305586270103599759372) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 1116994971498381370) (lf 117108257235077) (lf 117108257235077)) (node (lf 20669939748) (lf 7822257251347178405932) (lf 20669939748) (lf 20669939748)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 9932832788) (lf 2007261) (lf 2007261))) (node (node (lf 981886983952621706) (lf 1035944469373550603) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 8633977046484216512566) (lf 12819292319) (lf 12819292319)) (node (lf 761941) (lf 134702523744288) (lf 761941) (lf 761941)) (node (lf 3522857) (lf 909828290536620064) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1105927) (lf 3457383) (lf 7674737351848366751806) (lf 1105927)) (node (lf 30239321546787) (lf 837753097870065688) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455614601) (lf 954875276826345536) (lf 114912455614601) (lf 114912455614601)) (node (lf 65427854647335) (lf 6272586614173472079880) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433735) (lf 1026915282100977708) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 102258876825640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 8634058123372137234508) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7305658327697637818380) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893331) (lf 128652189450304) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 8412616112101741101100) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005383) (lf 134702523580428) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 108861718052886) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 1117012563415990362) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8412697182392592056374) (lf 14161584323) (lf 14161584323)) (node (lf 15101321423) (lf 1103496268921569316) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 91270471270436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 111063962566726) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 1116976278525181976) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 1053962166686400576) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 96766150443016) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 954863185889493046) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1008916274136809512) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395921) (lf 9150566961834990714964) (lf 53331750395921) (lf 53331750395921)) (node (lf 811091) (lf 114358605185036) (lf 811091) (lf 811091))) (node (node (lf 48930482233365) (lf 1026930672914726923) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104751532957909034) (lf 8412697176895033917484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 7453232287984164061210) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 1035953267949748324) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 954865381221597242) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 134703463465030) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506497) (lf 7305703377987562766374) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 104464745218086) (lf 286725)) (node (lf 6509830169) (lf 1117018059967332363) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 1053944574500143162) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 1103490773108179006) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 900799099506311300) (lf 3219847) (lf 130855172161606) (lf 900799099506311300)) (node (lf 1400875) (lf 8412616101106624823320) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1117015860944044096) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176132714901618730) (lf 12349145096) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 11879456905) (lf 1035927979182309430) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 1008918473160097832) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 8486529211176512684116) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 82473304375316) (lf 2007251) (lf 2007251))) (node (node (lf 10330573015638421438472) (lf 1117002667811340360) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105016045559963) (lf 8486511174787770613804) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 1103496267847827476) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3473749) (lf 12349472816) (lf 1204363)) (node (lf 11476967587) (lf 918817891967893528) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8043735281518988918842) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 134704133767248) (lf 15369789635) (lf 15369789635))) (node (node (lf 112709673787525) (lf 900803497686532120) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 8265123213309972791320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 8486457146985404858440) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 114358336749576) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 1008908580172857402) (lf 12013756563) (lf 12013756563)) (node (lf 417811) (lf 1053965465221333032) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 25233924184) (lf 936849887495585812) (lf 25233924184) (lf 25233924184))) (node (node (lf 828750302635262088) (lf 981901276059746388) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356244511) (lf 954863182198341686) (lf 35738356244511) (lf 35738356244511)) (node (lf 990912328639266970) (lf 1103469879971020826) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 909811793030365210) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 936857586492899398) (lf 4630814725)) (node (lf 6778298373) (lf 9150359763266782461976) (lf 6778298373) (lf 6778298373)) (node (lf 40136939708425) (lf 9150611983537613340730) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497681061) (lf 828743704423596040) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647215) (lf 126452897726504) (lf 647215) (lf 647215)) (node (lf 103915460059301) (lf 981879282806915112) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 9150620998433449492552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 7010456379322219577356) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558434312324) (lf 116557292929088) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638307581975) (lf 954857684640202796) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731908) (lf 1103486371437723656) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 134156258083004) (lf 84672461881366) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1812111373) (lf 1117009264881107028) (lf 1812111373) (lf 1812111373)) (node (lf 1441187619047604256) (lf 8412634131997808754742) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 1103496268653133856) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 107762877497376) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3539307) (lf 114361960628286) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 8264979098121896673304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 1053954470104891456) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407143526567) (lf 7674566185375712411656) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 1116987273641295883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1008908577555300392) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 9150593979034708475980) (lf 14966989007) (lf 14966989007)) (node (lf 15973843120) (lf 855785093665898508) (lf 15973843120) (lf 15973843120))) (node (node (lf 12282159251) (lf 918844280247222283) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 8265060173910305767468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14899888278) (lf 134699570364428) (lf 14899888278) (lf 14899888278)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 14967070927) (lf 134702523793446) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 11140792358) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1117019159478976519) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377215173) (lf 8043681238323460374586) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095008) (lf 1103490773510832196) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 106507) (lf 3441021) (lf 13959364688) (lf 106507)) (node (lf 90067113590792198824411146) (lf 7822338305145354944536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478226456714) (lf 1117019159478976576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207851638955) (lf 855758701897170952) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 1053942377691824182) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622121) (lf 981901273039798312) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206735) (lf 9150621005030519259220) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 84672327663636) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 981896878281670732) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 8634103141776224976940) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 9933119508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 855785094605422618) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3211609) (lf 7674737344151785357360) (lf 1597587)) (node (lf 12013854883) (lf 1026904284635398168) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8634031091878768312378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 134705073340504) (lf 15504007331) (lf 15504007331))) (node (node (lf 918813498284261508) (lf 1008889888743620632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131661) (lf 8412724187497681911832) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 8412697192288196706376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 828743704692031500) (lf 15906726061) (lf 15906726061))) (node (node (lf 172051) (lf 1035930177937129530) (lf 172051) (lf 172051)) (node (lf 12550856883) (lf 1117021358502264872) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 7453367392674450538516) (lf 1007707) (lf 1007707))) (node (node (lf 6107389979) (lf 1008922871206674443) (lf 6107389979) (lf 6107389979)) (node (lf 11732412989545260630046) (lf 1116992771199598646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869909) (lf 1103490770692259866) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 90170691190816) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13960151120) (lf 13221568645)) (node (lf 94569074278532) (lf 7822239225953552613400) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 954873077803057216) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008066820260004) (lf 828744803935240200) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 100059853537320) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8412670172889455689804) (lf 5436465227) (lf 5436465227)) (node (lf 1958095) (lf 84671790792716) (lf 1958095) (lf 1958095))) (node (node (lf 84022336846697872777953286) (lf 123154362794048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1035922479140831276) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 134699301928968) (lf 117112149942421) (lf 117112149942421)) (node (lf 1818814) (lf 93468555034646) (lf 1818814) (lf 1818814))) (node (node (lf 1279072873855795220) (lf 1026940570868416602) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1103512761327796256) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 936836689329520672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3359091) (lf 8191246189211708604484) (lf 1122313)) (node (lf 127005875364007) (lf 9150422813661565763608) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 1026937269984591936) (lf 58829174317131) (lf 58829174317131)) (node (lf 130857387704486) (lf 90169080578056) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957261) (lf 100064886784054) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 116553870213160) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 8634112166567665778764) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 101164465717260) (lf 1007735) (lf 1007735))) (node (node (lf 18143619768341) (lf 954873081494143048) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475160) (lf 8043735273822407524396) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332425) (lf 1103464382010146836) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 720660608680460314) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 1053965465221333003) (lf 10805829783) (lf 10805829783)) (node (lf 55530236715075) (lf 8634103147273783115830) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967070879) (lf 1103490771766001706) (lf 14967070879) (lf 14967070879)) (node (lf 3244351) (lf 7674737337554715590692) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 12349423658) (lf 1106053)) (node (lf 123156108132504) (lf 1117021359509012586) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747289221) (lf 8633977048683239768122) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1103492972668338246) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3383707) (lf 15972810840) (lf 1155211)) (node (lf 102815948431523) (lf 8633995044390051610648) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 8265060189303468556360) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062978719843958954) (lf 882780299661443080) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3422740499) (lf 900822189115768890) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 1053958868151468072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 8634085152666482901082) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007253) (lf 720657310145576980) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349909) (lf 1026932874555457612) (lf 101715631349909) (lf 101715631349909)) (node (lf 855787295844155546) (lf 837769590544482358) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 1103473178237517846) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 12349292570) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3440987) (lf 11811881008) (lf 872488965)) (node (lf 8338730055520019054755) (lf 6862963498122637312024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 8486484160886587736122) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 16443621486) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 94567328481320) (lf 139275) (lf 139275)) (node (lf 59926672416781) (lf 8634103130781108699160) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 8412724213885960978504) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 7674512144379207122956) (lf 15906676941) (lf 15906676941))) (node (node (lf 172037) (lf 1053944576715079738) (lf 172037) (lf 172037)) (node (lf 12550824083) (lf 8412535047308448284716) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 9150639029324633423974) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 7674755343157132083220) (lf 893021) (lf 893021))) (node (node (lf 120409073868947) (lf 1026937269984591883) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 8265042165009354391606) (lf 12819325103) (lf 12819325103)) (node (lf 6510321741) (lf 1103472079396962336) (lf 6510321741) (lf 6510321741)) (node (lf 3326247) (lf 855785095008075808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 7305793463174249873470) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8486322012608304431128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 1035937872303685696) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892455) (lf 675614716802023432) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 900814492534374444) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 1026920777309929512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 87970325725196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256632915856606773254) (lf 126452897726528) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 7822320301741961707564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 1103466580496564236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 12349259798) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1035947770391609434) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 8634031089679745056822) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321435) (lf 1103489671851704356) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 130852622024736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 114362363281476) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 1008889885857677336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 1008926169741606976) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 6494019600652427411464) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 918834388870463542) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 918844280247222312) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8412697198885266473044) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 7674737324360576057356) (lf 1007715) (lf 1007715))) (node (node (lf 48930482233367) (lf 1008916277022687304) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 1103472078591655956) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 6272640667264605274138) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1117015862219309152) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 9150639002936354357302) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 11812167728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375425) (lf 122056797306916) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 111062083518506) (lf 1597573)) (node (lf 2617548835) (lf 819738698689347608) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8265060181606887161914) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 134703731114058) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 83572212170776) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8412670144302153367576) (lf 129205167022243) (lf 129205167022243)) (node (lf 51132458688525) (lf 9150503904843137646664) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742797) (lf 891787498916200456) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 918836587893719098) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1053962166686400552) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 9150612001129799385178) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 720660063086346376) (lf 1053954472319729740) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685099180) (lf 8412553067204515938358) (lf 12685099180) (lf 12685099180)) (node (lf 120410684874907) (lf 1103490770423824406) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 7674737332057157451802) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 891820490707484740) (lf 1409392645)) (node (lf 3020234789) (lf 7822194189957278826520) (lf 3020234789) (lf 3020234789)) (node (lf 8486430125394151096454) (lf 8486511182484352008250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603340847750594596) (lf 7305541231908302716936) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 385035) (lf 112159246352424) (lf 385035) (lf 385035)) (node (lf 11068532859376786243596) (lf 819749693805658152) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793800333) (lf 8486529204579442917448) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627121710) (lf 82472767504396) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 83572884127876) (lf 109960223064128) (lf 83572884127876) (lf 83572884127876)) (node (lf 20669939732) (lf 8043618180232095678508) (lf 20669939732) (lf 20669939732)) (node (lf 1744981) (lf 1103469878763061256) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 130851816718356) (lf 2007229) (lf 2007229))) (node (node (lf 981886983751221386) (lf 1035944471856726100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 860289795624386718) (lf 9150485880549023481910) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 761933) (lf 101165808181280) (lf 761933) (lf 761933)) (node (lf 3162411) (lf 101165807894560) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3359083) (lf 891817185730150462) (lf 73735)) (node (lf 56628003282983) (lf 7379535382582227583000) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455598217) (lf 981896874993221696) (lf 114912455598217) (lf 114912455598217)) (node (lf 13208400242012121219142) (lf 828747002958528520) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 900822184887795752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 16040960177) (lf 7453250294686092181516) (lf 16040960177) (lf 16040960177))) (node (node (lf 100615985504407) (lf 136348502523968) (lf 100615985504407) (lf 100615985504407)) (node (lf 855785096552530086) (lf 8486403088396713525292) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967005335) (lf 1103489670241091596) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 114359276273686) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8486484158687564480566) (lf 15235326147) (lf 15235326147)) (node (lf 1843423) (lf 134701180977188) (lf 1843423) (lf 1843423)) (node (lf 3359031) (lf 93469494558756) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 936857580050448454) (lf 84122371432581)) (node (lf 26940786663433) (lf 7527172385566955733016) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 1117012562409111616) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609034) (lf 882806691161735176) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10805715085) (lf 981884783653765174) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1035937872303685672) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 8412724220483030745172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 9395961868) (lf 811059) (lf 811059))) (node (node (lf 48929945329673) (lf 1026930675532202056) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909018) (lf 8486484153190006341676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769369) (lf 1103486372243030036) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 1053967666190827620) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 981886979388473402) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 134703731900490) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 96768163708966) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155659) (lf 3227975) (lf 7674737338654227218470) (lf 155659)) (node (lf 6509830161) (lf 1117018061242564708) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182403) (lf 1116994970222854202) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 1103496270666399806) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 900803497552822404) (lf 3375485) (lf 114362765934666) (lf 900803497552822404)) (node (lf 58826892337187) (lf 8486403077401597247512) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314768067) (lf 1035953265466703936) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 1071957875511640072) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940553) (lf 1053942375476805639) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 1026932871938015272) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 8634103163766457532500) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 828747003763834900) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929301) (lf 1117002668079775816) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916399648923) (lf 8634085127377715462188) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909905995) (lf 134700107235348) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 7674611231267590848538) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3490133) (lf 7305766433879904206896) (lf 1335435)) (node (lf 12013838499) (lf 954846689523728408) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1103503968455868496) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 954846692946640920) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 8412697165899917639704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114947140) (lf 8634031099575349706824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941739) (lf 9127526408) (lf 1941739) (lf 1941739))) (node (node (lf 14161240211) (lf 1008908580441292858) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1117015860944044072) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 8634103170363527299168) (lf 6107586627) (lf 6107586627)) (node (lf 2040052) (lf 101165002588180) (lf 2040052) (lf 2040052))) (node (node (lf 1269787) (lf 981901276328181844) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 1008906378532094006) (lf 35738356211759) (lf 35738356211759)) (node (lf 999919527894007962) (lf 1103472078994309146) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 114359544709146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 13289062470) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 6863008534118911098904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 9150620990736868098106) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 666607517547266056) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 9150639012831959007304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 7305604284502109274124) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 116553870213131) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 981879282807078956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544200349672429731860) (lf 1103490769484300296) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16040845503) (lf 828750302432985110) (lf 16040845503) (lf 16040845503))) (node (node (lf 6241345557) (lf 1117009263874179083) (lf 6241345557) (lf 6241345557)) (node (lf 175926222913568) (lf 8486421108292781178934) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305037) (lf 134700912541728) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 7674737335355692335136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3162479) (lf 12751405118) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8412553050711841521688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699792520) (lf 1117004865827602496) (lf 114362699792520) (lf 114362699792520)) (node (lf 127008828350631) (lf 720650713075810312) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1116994970222805032) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 8486529206778466173004) (lf 16040730831) (lf 16040730831)) (node (lf 130857723101360) (lf 882806691430170636) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12282224791) (lf 918844284475113544) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297241) (lf 8412634126500250615852) (lf 136901614297241) (lf 136901614297241)) (node (lf 14094483606) (lf 1103503963892465676) (lf 14094483606) (lf 14094483606)) (node (lf 3178761) (lf 7010483408616565243930) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 1035951066443415563) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8634085132875273601078) (lf 15235375299) (lf 15235375299)) (node (lf 1827035) (lf 134701315194918) (lf 1827035) (lf 1827035)) (node (lf 3440955) (lf 999900283352629284) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 122056931524646) (lf 548883)) (node (lf 123705863954585) (lf 1117019160485757030) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 8265042167208377647162) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714698912) (lf 1103496271069052996) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 221195) (lf 3473789) (lf 122059750096976) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8043699234030272217112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 1117021358502264896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690250) (lf 104462731952136) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 1008922871206674472) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 9150639019429028773972) (lf 123709085556937) (lf 123709085556937)) (node (lf 134155586912434) (lf 6051252713483388846100) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 101715631349911) (lf 1008918475777507404) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911211163) (lf 9150611975841031946284) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 1103512760522489876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 891813891624452122) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597603) (lf 3342681) (lf 108863462883376) (lf 1597603)) (node (lf 15235080355) (lf 1035911484024356888) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 9150539925943575281722) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15772442819) (lf 2007128) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 1053925885017407512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8486511163792654336024) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8486484168583169130568) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 7010429357724455305228) (lf 1941733) (lf 1941733))) (node (node (lf 204821) (lf 1035930175722176523) (lf 204821) (lf 204821)) (node (lf 12282388643) (lf 7527091331768779194412) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 9150639026026098540640) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 7674728321559367811092) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 1008922874092453972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 7527172402059630149686) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 1103496268250480666) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 828753601639006240) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3391845) (lf 1507416) (lf 10000375941)) (node (lf 125355869642914) (lf 8043600154838469885976) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 981894675969933376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099004218327990436) (lf 7231799291609604079624) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 918834384642424872) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8486457149184428113996) (lf 5436465223) (lf 5436465223)) (node (lf 1958063) (lf 828750301761896460) (lf 1958063) (lf 1958063))) (node (node (lf 10256524826167014998022) (lf 123154631229504) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107957911) (lf 1053936877918748716) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 16442785800) (lf 121510330671253) (lf 121510330671253)) (node (lf 15973728446) (lf 96767089967126) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279072873855795212) (lf 1026940571136852058) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 5570601027) (lf 8265096208204882935862) (lf 5570601027) (lf 5570601027)) (node (lf 12913153249393756454942) (lf 1103473179177041956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 114359947362336) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209157) (lf 3391859) (lf 108864805060676) (lf 40133852209157)) (node (lf 819750800901554310) (lf 900803493190172696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1035944469373550656) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008761233574) (lf 828753600028393480) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 2214731785) (lf 900819990092513334) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 123151745286184) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 9150621000632472748108) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 12349177868) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 981894678989979720) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475160) (lf 8265096202707324796972) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769429) (lf 1103466581033435156) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 87971265249306) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 1053965467436007520) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 9150611981338590085174) (lf 55530505150531) (lf 55530505150531)) (node (lf 1827023) (lf 134701583630378) (lf 1827023) (lf 1827023)) (node (lf 3277119) (lf 108862657576996) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 7453376411968333201450) (lf 1138821)) (node (lf 123156108132496) (lf 1117021358502264843) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311429) (lf 9150485882748046737466) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1103496271203270726) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 102263909990407) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 9150503878454858579992) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 8412634141893413404744) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 107761266884616) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570224147) (lf 900822189384204346) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 1117009263874179112) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 9150593986731289870426) (lf 14027432081) (lf 14027432081)) (node (lf 8121147495) (lf 87970862596116) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094446217) (lf 1035940071326973963) (lf 101715094446217) (lf 101715094446217)) (node (lf 846779546229620890) (lf 7527109351664846848054) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 1103475377260806166) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 7305793443383040573466) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 130853695766576) (lf 1409359877)) (node (lf 1351717) (lf 774702703086764056) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 8634058113476532584506) (lf 15503794375) (lf 15503794375)) (node (lf 55531981545509) (lf 5534653800828964536328) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253969) (lf 102263641554984) (lf 253969) (lf 253969)) (node (lf 59926403915789) (lf 9150611964845915668504) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 8486511190180933402696) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 696341) (lf 1116994971229945914) (lf 696341) (lf 696341)) (node (lf 837769598262853778) (lf 8633895976193365557292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 16443179131) (lf 1728659) (lf 1728659)) (node (lf 208915397443676) (lf 111060607123476) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 837756402512576650) (lf 1026937272601968724) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325087) (lf 8412616117599299239990) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 1103473178908606496) (lf 794717) (lf 794717)) (node (lf 3408169) (lf 882806692772347936) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 882809986475393086) (lf 13221666949)) (node (lf 125355869642884) (lf 8633895965198249279512) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 1053952271081603136) (lf 114912455614661) (lf 114912455614661)) (node (lf 56631493189671) (lf 5903651732698609958920) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 918828891312324652) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 1035927976698888232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 8412697194487219961932) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 7305649320498383061004) (lf 16040943823) (lf 16040943823))) (node (node (lf 87421443301523) (lf 126450682822667) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642841239) (lf 8043681230626878980140) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 1103469879031496716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 104463671476246) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 1053962166686400523) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 1103490771363348516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 13154058308) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1026904284635594776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1026940568519524416) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930565173323) (lf 828759097586614280) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 5436088337) (lf 954863182198259719) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 954873077803057192) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 8486484175180238897236) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007699) (lf 108861046964236) (lf 1007699) (lf 1007699))) (node (node (lf 48929945346057) (lf 1026930672914726919) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 9150539918246993887276) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 1103473178103300116) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 1035953267681312868) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 900822184887844922) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 134702926594110) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 130852890460196) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 114360618450986) (lf 1204359)) (node (lf 2885984291) (lf 837753097467265048) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8412634134196832010298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024067) (lf 1103503968053215306) (lf 6913024067) (lf 6913024067))) (node (node (lf 5167751181) (lf 819738704393715736) (lf 5167751181) (lf 5167751181)) (node (lf 6862972516324592599178) (lf 8486457120597125791768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551710733) (lf 8043735289215570313288) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 108860778528776) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161191059) (lf 954865384644313146) (lf 14161191059) (lf 14161191059)) (node (lf 450611) (lf 1117012562409111592) (lf 450611) (lf 450611)) (node (lf 15101206673) (lf 8634112174264247173210) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161176) (lf 91269397528596) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828750302635278484) (lf 1117004866834595916) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 1103496267982045206) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473693) (lf 891797394520850458) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 909834889216999492) (lf 2483134469)) (node (lf 55528357437477) (lf 8043555118842196099096) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8634085135074296856634) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 76974940848136) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647179) (lf 116557292929064) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 94562295316520) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 8634103157169387765832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943847) (lf 6272586616372495335436) (lf 16040943847) (lf 16040943847))) (node (node (lf 116558434312338) (lf 109960491499584) (lf 116558434312338) (lf 116558434312338)) (node (lf 169328146415636) (lf 8264979109117012951084) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972369429) (lf 1103472077786349576) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941725) (lf 6272586621870053474326) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 1053958868151468043) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 7822338321638029361206) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1103486373048336416) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 999900283084193824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3391851) (lf 108864402407486) (lf 188423)) (node (lf 56628540153895) (lf 7527109335172172431384) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362699792580) (lf 1008918473160097856) (lf 114362699792580) (lf 114362699792580)) (node (lf 13208400242012121219110) (lf 7305604282303086018568) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433759) (lf 1035922479140667403) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 918836583665713192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8412724216084984234060) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 93467883945996) (lf 16040730801) (lf 16040730801))) (node (node (lf 10671562903) (lf 136347495432203) (lf 10671562903) (lf 10671562903)) (node (lf 855785096552530070) (lf 8633977040986658373676) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14161600663) (lf 1103490769752735756) (lf 14161600663) (lf 14161600663)) (node (lf 3326211) (lf 10067050518) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8634058111277509328950) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 1103503965503078436) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 828759099465662500) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 114362497499206) (lf 110511187435657)) (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 1026943867054456896) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609002) (lf 891813890416492552) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1053952271081603112) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 8486511196778003169364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 5903633724897170210836) (lf 679987) (lf 679987))) (node (node (lf 48930482233353) (lf 1035937874518523976) (lf 48930482233353) (lf 48930482233353)) (node (lf 11585104749883086422042) (lf 8634058105779951190060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426767385) (lf 1103489670777962516) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 828755800259641370) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 1053967664244621323) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1008908577555349562) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517664) (lf 134704134553680) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12404051a78a2212fa3c9c8830f251ece00991a70f6547ee088816d029947e60168422a3ef116c2b351f58e4e0daa8f9c1ed01c947c60178422a3df088c12951ed82b204a2128c22304a147ae21b8566a1670264859519f80ca012c04245d181fa084a063c5d1018e467c41e51e989ca1b9a8f3c1ed03e215923bfc77f018d463e0c8918ea3cb012c86651e3821a138c07251e1821a472e27280e4a307460c0504081831202023bcc0c723961de28a7c2eb229d477e04c82f701c9123604d848ca3bb042410951db86320392248c09b0921476603482f901c9475e27a86eaa3ab144c37551d381a2038c18d4005868a00128e8c0350141473e0c78212a39b1dac3e051cb9106205c27f51c981fe1baa8e3c51701c9053e02e8173029d471606680df0635470e3bc80c6a2a34544132486f911621bc380517b80ba09ec01c8074a2b305cc077827d05ca00123b6c5f90a01001602e876d107e1ecc131800d000a45623b6c05d0eda1e2c8bd47ef90d21fba3d2c0c70f4a08328b2c013018e45943a95169813245a286bc05521ad470611282da901b1fcc4065183a306031a8dfc051058e0894126477b8ef6031a8dec2fd0dc546ee8d483c6a2ab088c8aa51b9832a0dca8dbc76b0ee946d6089814c851b0ddc146514980d245228d9c091051946c618783c68fcb222c3f251af90361fcc3bb51ad80aa04f28d5c0ff059a0c6a8aec09501fe0b348ae51a990f21fe28d3c83f0eb5469639091a38e6e21dc4458888a3431f5c3dcc86b0f71467e434877ea2f3033406c91788ec71d8c413514985f24522419c88b1065467638c872090f321ec43c47818f02031a8cdc5190c25208644588208fc70c8419e476587821d943f151998a261b9a8cbc32106754656190837d0fc6225443a8720a327139c072517581f645d28c8c06703f20d4c0b45189864246223dec8830f79463e07d8080a31b088432c82668f5f21cc3d7476b90e61daa3e5c06104fa1f2a8c5c05f029d1d5e02f8756a3130cec892837ca30f22543f15185867644d689a87208f9700dc03a4773910a1dca18ac7cb062942d63808737216a21b23dfc8850f7d460e3bc88830ee1460607582b1062945d604a91748efb1df4063480790e6201a8bfc7b3107e202a8bec1130f9d45ee03a800302991f363b988850f9945e602480808f9f1f3c063478790e61e1a3e7c77f21c605323abc0c70efa1d5c3c381548ebb1d743e7517780a209323c1c8830f0545d602380aaa2c3017c8b0514d80be00e4077817300ea031c8a68766a2ab0c14034835104dd1e5e43487968f5745543d5517383be05328b8c30506c145be44187aaa2db0194040516b81320c048b4c225054d459e063877d0eae201c2155165910a1dea8b1c0c70f4b45343d251618226457e063877d0eae1e1c0a7515d80a202aa8adc11902d11e263c488690f6145660a6807522af1e0c8aac8830ecd095e04c8256a1b3026c86c51538eba1eca42fc88b10bd45463d980c70eba1e0212bc3010545093e127801b04ad06ee04b81ba837f025c0df514f8442098a0dfc121037d1f2e06387cb229b220c3bc514b80d20c148a4c22304dd021e0328086a28f01a4182822304e1451600e9143805e093285fc04d217d221e4438736a283025c0df513f8d8e1d2a89ec715081217242a85125a24a1f8a394c7150e5108b6116822f0e1d1d8e3b1887ea27705841b051398e2e1c7a89bc1ad0399444e88987e2a26b21dc3e9c88b0fa51d8643c87610ff20f02899c30b078144c60858216a2531cdc300912911111fd686d80308ecb1d943fa512f84160f0a896c3c3069244ae3fa87dd912a1f72894c88b1085449e10483c28fab1f541e187610ff1449644a87d0a2470cf486ec73721ba1f52890c4f50dc5447e358874490e321c4380511d8a2e1b9a88dc79d104721ec4114831906222543cc47918ec61e4288cc05504a1445e41c88490fd1445644a8830a227225443a511182120c6a393c7110e4d1f863b087e10691443e2c68701106a21ec438510da20e1c3a885c79d221321ec3ea5107805600b4319510584660c0c150510386020a7a880c2ff054143fe2e486b5082612fa87ec5fd108b21e443d8844a1f71c4c325873f0aa143e600c802d083943de1138225072d43d611282c5053d43ce0328105010143c608e813ca18b0f7c86250ef813613a41ef8490a1db046409e50eb827a00ac12950e987360e5a873c4471d3d439640490e390d21e22870c0d701ba00c286fc73710a2437643d888ca1b7089c114870ea1b313ac24850d7832a04f286ac6e30dd60bf4869c4f301c943462e384c4a19f1c242b250cd820601940cc8080a197171c264421b8196036410b42158436033410a4c0796a20e6c60350c98e221ca2863c065020a0212862c09b09d21222861c6090e8942f604d83d921794306271806b08ae0f5c21e50bf80ca041c22e8084a17b12bc2708488a1771cdc1e0888911161fda85cc5af0e5a11c434e90b78b161cdc41890b5912a221a859c303054542c6115829ea15f1cb434e84710d0142b6390863d215721dc427c88b109d42a639b87c710d6223a853c5c70e89429639685af08e21642851c5ab0b19428609381b8a13f1c24337866b060e09ba84ec5790e491c8e38c8722a13714bc2988030a1331cbc19383a106f5425e11582ff04ed) (ReplayFast.packedGroup 6 0x1d2a95dc5c3132d4ae6190837e90cb1a6443292a70d4e2164504872b110d4ade11282a0a54b024c04892a490cb1a64049808d012216d44cb86b90d561ad446f8a0913f2186434188650f920aec11f88c6a56b21e443052b3a3461c7a958c5b7255f023c04692ad8412073a955c7e710f21c7a954c4e50a3e0392340c09301221aec3608680a54f024c04886af0d4e27e450492a58c321a0a340c6811411202e292859084cb0184405880722a61df40048264a547024c26c8848a543025407e80e4a53f0064126529d8e821d0c25f529b8b86169294cc0530159432e246849107b2432a94bc05504a549460859250a39707c408591caa52b1e0c3b852938e26094a948c6290d1d4a3e02380aca51b007c0dc45e58bca4a2e299859ea51307cc09081b6a50f166485052858a6616fc2ea859ea507046c0f581b6a50303b402084a1014149fe0db81bb024e167a8e7c109239d1b7636e8744a36b18c48da46638cc61c3a93ec6df0e9149ee319870ea4f309ec8a7483f81be084a1f1c5dd0c150f861f183e10e1d20f6406842a8f130d1441f878904c5174e41e85d29ea33d4481c527787ba107293ac4e3087949ce2958550a4e31c9c1b9526f8d9a1d22936c2fb22211eae10e917b0f56098a935c06703f20392934c2fb0635499e2ee874ca4cb114c03b876f103614028acc05522b1473e0f691cea4c707ec0b452618d561a5292fc6d70e914976082922ea4871a9c921525b8c46192a92cc6a724af1b04349522f809248ba92ac2fd063547ce03391f28dc31b843a252538212148437090c2a4a3181c10b524f83fa0ef2926c5c90e89492e17d81fd23c149260fe90d2a313087c1479189048d491e295913ca48b1b0c07251ff83f2019c8ff50d38612434a921c6230d2949063538694a47f0c841bd523d8b92154a91dd0db04a548e6871875885a70b4c1688744a46f040425d80aca417482c3b3523587ae1072919c02f083d48c63a086eaa45f065c8b650e783be044c873522d80420932915c5bd240548a61bc90b4a44f436c12a52258f56453a911c4f107ae10f28cac1df2329488638087d0a43f012c8b647af8f5e1f0290ec16b0425486e1de83090e9148661e5842ca42f04640b442d98a321baa16ac2d90e820b5290ac5110dd5484e02880fd05a202aa908c6ab0e89483e86f8640a41b44542c5520b8f06053a904c101097202ba903c3d70841481635682daa4071cdc3fe83c2a3f7171c10b43dd87ba0f6c38751e3a2ae45ca8e8c309238717743a451958ece1e0c8c5518d868e1f743e851898f521f028c1c103032645fe024916c8f6321b442385fc82ab1ec487181548f5f1ebc8a75159823245460c5813ca29b05cc8b950eb820202aa873c78702a9428e8bf842c912b044c0aa4893811a460a448c06122a1223e38c9194911b07648a6428d81220a323b6c4d10ed9222e031918c91130154875488583b247ea441c06b23c5053e0ec814e90f707648ac4873811a4742438c72f231121ae02a824c90d3114c873407980ba01e203ac05d00e901ee02e807a80ef017403b46858e561a12340c72b0d011a0e39586828cff1cac33f467d8e5619f22c7c72d0b1d162e396858a84c7018413140a1811a0282147c091051d06be04781ae885b018c216442b80c610aa218c063086110be031842e84cf0184133426580c209920aac05f02a9054602f815082a7017c0a9414d80be05321bdc72f06f5164639685908b1b1cb42c648678e5a428a1bfc72f06fd0df6397837c8103019c040486390f621c2428c87b10a12076445881c87ab222c1ea4811911620423e2c88b0f891e6e445879a8eab21cc3aa47a990e61ea2424c88323851ffe44188668ffb1ffc3fe47eb8ffe1faa3edc7ff0fb51f263ff87c88f771ffc3dd47a38ffe1e8a423c849108d20e64248838904f21244134815909220523d0c8490f412176435886290b721ac42d481390d6204a407c86b101d214e43588528e0322543804859912a21723f9c89510b114a63f9852890831fcc420482f8fe620ba40dc7f3103520f6434883c8ea722143a94803910a200a3d3c8850f4d1cde449873690db224439b481d91121cda400c88f0e6d1d7e44687368e0321b43804529903a14a21eac80107a9004e3af80128eb71d6c00947598eb2004a3aac75500251d4e3a98012a29f01848a751738226017c8b9520181f6011c8b6510581324412880c0992201440e04c9102a1e3015487850f5813243d2244c09b091102ce04a80b2815f0254057464d8e261932137c06904dd122e04d848a891f026c247427780d209da139c06904e509c6034827084eb01a413a42a781320a9a14fc099053d0a8604c82a08547026415150b1813242c2152c0990549154e38a8552887b01ac21e416980ce05a2041c065010502260328088815b025405640ab812a02aa058c0950161192e389864a8ca71c4c329464f8e26193a328c7130ca1156638a85588aab1c542aa45518e2a15422abc7150aad02160328084a143025c85041b9812e06e20dbc097036d06f604b81bca18f012c863509780d2425a8ffc309232547f603381ed031e05a28adc1ed00ce061c8ad51b58c5e00c28c7c7d70f8f21ac3e347cb81e21f2a7ffc04700ce463a41fc1e100c20d148da474f8d821d3a3f8c83f0fe13d467ff83451ea143ce02590f28103)) (q (ReplayFast.packedGroup 6 0x34c1de87e111da16a4397802501a605a404a80971d5e20743fb83c303fe225c0c58ee51f193abe3a1873f012a02649ae88d105b60b74185823707821fdc47ec7d3232d1f8606980d5077a23a401281690192026c04a87e10fbe4a1410b889703163b9404b8f8c912f025404b88fd1e151f7e44b87de8fc31c6419381470fc124069b0936512021f7a47eceaf1e26071476847df91d223f438c8327028e03540698095077a252c1d08f9306923abc1be87e50fbd2406069936525be23a406a83bd1d8a499c06980c9042e2402762cecb1d8a499c9ac4ec5828e06b404a80971e123b140e48f9324ce4d6a765c025035a3b2c8fe8ecc9e173efc7b34901920206b4765c095012e3b2c78547e1835a0df43f087e69d973db40e48ecaa6cb034c06a83bd26c94da6012801702854d9e2ee860ca6cb4d8444b88e9035a0094069816903164d929aec09b01321a7c351935d12194d9604b8f94a6c70c848914897a2b6009406981690316225a9b0c09b012e4d7e29985a4912f23f444b894aa36f00d403b91b710e54d76921890293df264c2b7898a938327042b789ee920323ec2b78900a6b725242b7894ea6b344b42b78949074223ea896c94f074224027c9c719064e0e8489647638ec6151a474c8e91f2527e64fc875ea6ab4bd42a24eed8d821b9a766c095012e3bb2474c8e90e4e24ea474c8e90e320c7c01280d302d2063c04b8ecd26aa459c9abc1c51edd4d5604a8ed49d9b3b340e091669d9b025404b916703923b328b3d13506793efe78481c91d893abe0e081c31d5d3e4e7c990c912753e4e48988e9004a034c0b480d5077a026c04b8f93112e3ed629985e70b4d3e4e06980d5077a03249338216912f02547c98ee50742225c4914ee59dca070c7da48979f2606ac44b809b012a022c1d39267124e08247678fbb038a16247888fbf031215847308fbd1f7203a42bc83d109aa459a7c9c0971eca3e3410483a124ce249a776cf271f260714776535385fe08ac138535185f24d2a15bc7d3103a0adc1a0534f8d3e0a24443918706f54d3611882330e1d4d2e1118270a693170c43253478126135c424534582ee054a778c49509423bc29a1c1f5071e06da9a0c109267f07bc072533d821207c4072533b85ee0afc99cc225053d4cde081921ea66b012c0415333a12a403432c9080a15742ac3905331886600c2994c06726514cbe30c8640a65b4c7c0728097072d3ac624b84951d614cae1b8836986d24322994c06b0ad14c9e2788748a64b01540a0532385f60ef2990c84710d91af633d86bca63f026418080e4a63b1aac348515f80be457a8e6d1cd23654c6e11091b2a63301640185317843e0abc8d953158c561c3a989c0a705b54c062749300a6230e3c881530f81fe02ba986d1090ff14c2e30b863ca61317143a253078b8a15420a2c11b036d04fe0a28019027d4c16296913ca1eb0c0c87a53038d4e1d12980c3df08794bfe4288860a5fb0cfc37e8640a5f71abc37544258d5e1d1220dc41b003a109297cc053096a0f6420e52f7863e1f6c19d52f5904e21b2979c5c10a5a154a952c69b25494bc6410884f0c761bec2a252ef8b720fe425552ed8a5a155a975c4130aad4ba60b0856aa5cf1034972c52b0aa94b8e20685588d07200442e868287b71c24326864b00b20f6c20e52e18b8a4b7e29585528f8721643e152dd8826194296dc48125094b663f391090fc54b5e0b0835ea5ab0a6487452d38b9a1682968c6230d1d4b3e2e184810b3d4b363d0886ca54f05842b250fb881a43ea8edc627006128263a086e293f3208c2a349d393a60cf24f3c6270c4a00c24e9c6f30e3d226e296859e90cb14cc2d0468193f2282443289e71136274c2df85d90d021d224fcc86513ce226c4e989978bb224be3608748913721944f385dd1135237e18b91da9137226c41b885d10ca279c46f85c7132e1d2404886bb0d8242bc50448df913620ec3d1886513ce023c04685b1039e07fc3064681913620dc42e92a710761fac047809301221aec34086850d3e1a6c37e88df13f20dfc389892f25930e6c3a2489b811e024c44d85232592274c2d88590a59314cc44d480b8b5a202a463c6cf01c9226e43289e70bba231c44d860a92af46a41e1489b90ca279c2ee87490d9a1b3c3a688c71136022c28f851301ca265c0fa85bd0b42255c4e952a78d324a9a957c13703a126ee42e880092af21944f388c7011e024c405858f0b2226ec2e685230ac6182c8608550918f023c04985a90b7e17144e9880b13752196463873512ae4abc3d087fb0f324454104886525770e7c1e1486590ca231c39a808f01261d343a585cd0d82163c50489d30d3a4aea432c865125e231c39a808f0122255c19092af06fe461c3cc4865918e219496489f90e261d141cd88df0d3e282431186c10d220e0c3a552c9918e219434d86a31412237c360839b05321d143818690a5830a643484a119072163a463c5b7118e282439587370f464ac44ab48c790ca4b044ab92c9125e231c3a287150e2226ec508856f255e1e743d1887925971cdc376871e918f023404892b107361e7c46f87c7057608f446352c98e5e023c04892c7910e0c848c3837ea58b179c3a652c385320e42960c957255e1e7c3d188132582274c3968736a5832194049808d0b86265c25484f5257f1b0437152bd8d82) (q (ReplayFast.packedGroup 6 0x1ac03392f30ad2175439389ab935615e44e2544b81b2007ca25544d80ca01ac0338e5101b2007c0f281df1d16397ca25c385036d512600a802105a6093273ac7090aad21062e485588b9f0b941758e7484c30ac4050411590fa1c92037c5cf10821e32006c06700ca07740f38e4a80070b9413e80f100b6000c3be816b00de201c08a8431001a09843ab544785e6224aa22c2892131510e384856aa8831f6c1a0543f8b9a4ca2001c0f104fa0b94424915f0ece000c03a543d80ca50dca0384471d4950ee8378451210150e6222844b20ed383670b844f1c1950de2258449211950d68fe8642a8671d1c37247ab84f61eaaa18c30b04fa3f62a17c39b036d50b603580651d3f3a7c2218e96a85714ac98354298baa06e2106c17503b20832a13d1351f7d509601180150e2a1c4c2104f6b8b5a3daa471c8e30fc54f36011801508421ad420e4f69a7da3da49e65423888a41daa10c5c924e5507e379833ca82f21dc3e98fbea82741fc2299080a79b504ca0b93cca83b09f446053cd80ca392273dc809100e438c3be800723151e0630c869b0c79196e310864c82931c242b341179cf639ca08ac2e500b61dec3c093cd0ea6454c32d8657022a045c1318701029221d438f88b0a837185c31d541984122572a0bc44b1e7550563e98340a82701ac799540b8b924b7aa04c44520813da600f801502853b4e03594092816411a763cec71ed207147694ec78392070476344258e261092781c1731e054bae29585c925d55036240868ea817502c2299409281950462db85fea81f0b3c18d540d80d64202a05d40909f21c9c0358065281615e42b6857b0bf6267c4e288b11cc617240ca92dea8175024032806b1d3950262248447280f019475354058046005435886af083d4a3606c928ca80721dc9b5c7d30675395e12091969c774dac3924e399c7238ec0e28e569c7307240e08e38a80340f473f53ff8faa1f8a9fec5b30bfd4fee3a38364a7f30c7c34f937ca7ef124c21153f58d5e192a0a5c3fd10061da20a4c14b0292459281ec449089e40f29f9c6b70e893fee099854a92a309044a84fd980d601a40328e711fb209fc7fd53f180d6019c2b353efa3fa0cea9f6c06b00ce4fae295856691ff23fc4f2825f11814fa674181751c994f9e0b68e4ca7cb4f940b981791e014f96788816f1e8d05560aa8266a7c7007c00a8140a7c3037406586b10a4139ee13c8e7aa7bf1f4c19e53dd80d601a43638670a74f04bc9d353db92b21f8a9ecc06900ce0ecc1968364a7af01cc7304fdf84fa09ec7ef53d58d6e194a9e9c27b1d494f4603580690c4219ba468c73d11a14f3e345868d0cd54f361728890a7970cb49e4c39b07254f1e1e5844308554f1602380fb01054386870843ca78713c421e53c18c521a5a9dfc4b5277b0f6424447c18eaa1f0414753bb8b32450244ac1df11294ee607e80aaa76f14d41f3870ea76b006c09e53b381f602129d8c41900aa19429d7c20b275b255c392536f8786151c41187f88d0f13b434383e70915198e2ee91c324ce4b849b3936f0c16456c1ab852b0e2a158c2a8866321814eae400885d0cf920de42e8836a75304bc09b8a9ca74f04dc45353a590ee213c31d510f8b621cb419381ad221d20c62c68831039d4e8e04f938ea7431b1c3a4539f8d4a129a9cec52b0e1d4bf6412882910a61f6c97e539b8c3218ea7b3c6f10de63d9a9ccc5330b3e4c042b5539783de4c7a9cac3f725e143d6311924321ea1a3a9c9c6210c954e46200841100614e3e0e9911b0a9147e600c91f8a71b014c059538b84be40029c4c621270f10dc33753858ebe442419d5383881a11929c0c6c70dc54dfe2e68600a6fb1c6c30e90b4a6f70e7c89f5379873e1d2a9bbc61721694dd61758848a6e7009c1375371a64217fa7d1c5c71f454dbe295936d8bba1592762c6a71d893c1e41385449da31a947684ead9e223c1c0e18eac9f1b16fc7c6536b90ee1f4c3f15365873e499a7d1c6b11f45237604d809911b94d7619e88e38fb6220438f48dd8d421a7446e924311c54d6e2de85b113194d6604a80170132009c12982dca69f025404c82db05aa1adc78452578c7a47f642987d6a25b0c7c097833c9f7f0c7c19e49058e321c5c4824fa5a1ba465a47ec8fd10ed3e8e04d80950a2613127c9c6190c793e3604d80970bb2168a768c09b01321a7c3518ed09edb11c433e4f6b8a4a151a480c09b012e170448048a9825e04dc4544f678a8e3b9619e89598fb620a2480c52d0b4923a600b8897804e09323efc9010fbe23a401280d302d203541de88972192025c76689df035a3e3244bc18f0316225a480c7df11d21c9c48783a112c1234694982dc8fc32004429863a8fbf3d9c47480d312021f841cf85a90e7e1cbc0648ecd24ce1d2c89f8ec50fbe085c89686bb035a23441d0895b12b23b9446948ed90ba19fa468c099012e2344476890d04120a247b14f67812a240439f874301320b6c06988e90fc20e7c0648ecd24ce1d2c76287df042e1b7c0d68f67121a0e844ad4f67a25a3d9c04b84711ed617249ac8fa89ed725041d088f49ecf026c04b8fa51ed617ec7d14f138c421c3a785c2dd1e13005c01382529dcb187434f8289137726ec33f4ed1933a490c4ca4ecd8136025c7da4ecb8e5e2072762c09b0132495a757c72f269d1f8648088e901aa) (ReplayFast.packedGroup 6 0x405e2ea860aa02308fc351930aa0130be413a5007805600641294fef844609ca7f6c6230d5219327f0c70d06c13f668ab8076816304040584f9f8a66179c2b14f9d8bce21927cbc05502853de682590530cf640527b8c3f9265d3da62e285529eb316c454c4f41821a04243084ef58c4219aa434cef51d4a21a47534ef5a86e504a770c12727753b6e03280fb21a53b5e22985fb0a013b4e10e82f104c53b1e07d928e9d7714b42d04e9983ee051273cc5b1226d39c638783dd1ca718b40184e4f8456440271ec121232138e6355862f08fe1a3a71bc6b3063538c600e813c9c1b0a6416b480585f209c21fdc0530155010622684a1008203b426783cb278e2014403880310320fec2b884fc9abf023c08981df22c926ae350863a8f971c5c30b93a50e411ef618f90b4800b185c3908877109e21bc398863a8007019c7b4800500061ef42258f5e8f7b019c032812b1caa111c2218e531c9e1ef471b87cb2652019c03286070392392a3d4c7750f52091a4d2c5c90aad15162d685250a8922ae09592e0911b4c8430147f18b3606e210dc24d0ca1053e09b88be8007000c0a7943f0bba001422590928007000c0a78f6902de04ac03380650e4e22c410d819c800700144d280651ed204ac033814f02de22ac0ce81ff087e1fc42259423111a226438e806b00d238c4806908909aa0f449ee89e526661c5c36f871f206a220400187fd129a07941e149a58fe200140a7844b1ed21124392887f108e50e43de8efd039216dc30147f1a87a00123e5c43f004600543f893ed0839053e002943d1ed2501c09587cb029e10fc06e80cb0a421fc6a058727135615b42b989f08f9705c4095806b00ce01940ce85690fe21754a1687bd251a1f2a3f8c8ab0e4e15e445847cb80ca38e2167c8470ff50b26386836484b7076403ac1112315001600282cf1ed201ac03a902f04b600147b482cf059205bc078812b087e0364035806900b6504c446900920f60b943e5876724a21fc4841488d8046005425790bd25e610723f8c1e7268d1ef60658015097202b212dc2cf00d650ea0a7c607265101d612d8075029d096e21f806b280a50ea0a7c06b025610fc06e80cb004600540a7941328761484929841d083e18242a987090c9a0b2c71e414f80d6036406594130a26085a03ac06b1c310016002806b1f9500160a782cf1ed205e407780d9019601ac0348067003e00540e481c100ea401c7ac8ef51f3a076405581b705520dd4002915d05863fb480c917b043a0bac8e64005803e03640db837500ce01ac7ac8069200e40b412d87cb04fa00143b3905b0f7a4d0c98d901880eb01ac0338f5b00d601a48048f69134a072403580751ded0b462e184c480eb036400f81b905a2053c1678f690196005405680ab00ea4574161844f00d6357c70684b50fe23fbc80d809304f62232706c44f00d641ba6afc06b09a213343f884b50b3641b23f8c06b20f501d60ec801f01b206dc1ba817901de01ac12d8d5f0fe201d4266907a9abf032c00a80ad01561ae406c801f0372170c03584b51c1a1d123f8c0910126405c815838f04fa001482c425b80d6007c17282f105d6409c9a1901080eb032c00a80ab05520764088817901de00dc035805b10921dec3e787670f7e01d43e58e7104b61fc48d99010934b07040358fa085a3053c7b4806b0e860b4430781c1134a3e82446c2eb111926962ea928c85a3053c1688f6900d63b1c16887430e7a0b3c7b49449134a3b4c4608e791ce1269603581c11f390b46167806b00d20b444d28ef51db63b4c6af941d1dc1357e034806b1db6036c06588c1063609ec1658ed6934b07247b442d181b2032c00f8015285e02aa164c06700d63d6a0a7cf69087e037406c80cb00d6007c168852127c2053c16489a50e8a170c0dc8ec6934b01ac0e48d5e85930374065843f27c2148403584bb1c321d120a7c2c91ed201ac034814f03923b6a0a7c2c9059e3da40a7806b04fa09ec4d2902f05963fba4d2c06b1c7a26947f0414f82f203bc01b806b00ce01d43b3878303923aec088814e85930374065843f05a214841678f69097212cc1644e7981b6032ca074e71a86201ac7ec827b1fc1397e035801500424a4c6eb4e3d802a48b24d2c0db01960c6a168c06b1ed20b3c16881c91ded0b460e080d90196007c00a80ad097212cc16885cfa50a06e2168c06b1f2e11447cf42c98196005405581c102f203bc01b80d900d601a4033805b003e0b24168839b036e3e6c7b88f831f2e3de47a083cd22f604442e78768859f0b3c7b447f18196005416380aa8b9f02441108752859f01ac0328e9d00ca01ac0338e51087e03640658023002a05c44d2853d0ada150c748841d0b9e47ec16745cf80ca01ac0338e5102e204ac06c801f033a514c4558e5f285215a2167d3cd00ca01ac6a3874500ca01ac0338e51022201a473880d9003e51348c5878b0fe20b3c72f81b728960dd474582f1068a0eb2167c06500d6019c7288023002a10740348e710196023c0e28e3d25f212e40558e991d360b2416784cd1cf2173c07c9160934b0194035812b01b2007ca2789a50372397a4d2c06500d604aca2794511c7a351c0658015015a02aca2a86b9281626940d692c9123d51560358065097612f474d844d1d21514e032806b0382398aa28c06500d64a340e28e5ea89f)))) (q (q (ReplayFast.packedGroup 6 0x1874a95c31f0e361c02a94c5bb27561cac09b85bb2a562e3ca948beeaa7f1d34a2583851f39476e329864d082e476a899c39f226554f62db8cfeaa77214c8088b14aa7316dc6355537a3fa0d028ded1bd0dd554d69808562a8071444264917508d11c8ea0187228f87186434d91b307d6132437186eb013a1aec185867d0f860af2a99d4e9170d54c6289860eaa5f1cac2dd869f0e6e1e8c3af9109026e0d0419e86fd0d060a1415782ab255e42ec0d3839f073154aea4e952aaa5b1bcc390552b8e5604dc2dd8f670ade2f8c5c195299f7e1a7c86e55278e1a0e62a92c5110dc5548e2998562aa43144c371551f8e364692a8ecfbf1669546e38b87208167014405955198d760c2c374551785f2041418d55158486544e18f833aaa23510439b4b678d362d9a10dc02f003a086aa83c0e301a2541aa87c09f09555436086831aaa17146437152f7a5ee1cdaa84c30b23ad2e365c686a30d422da25c6cb8d0d4a33a25b3c69f0d3a2d9a9d9d3b30541541e18d94daaa0b027c43688150955086e1f383d90435540e2b79312aa0316ec2db85bd199553fe02880aca9fb16f462d54fb8b7a3342a7cc5190c1553de1049202a9eb090457954f390aa215c3ed882729c60cfaa78c30b05ad53be33e94ed8d761d22011c02329d713a47cf54e98ade3d9aa73c4e10c15539616b82db00a202b408086ea878b1e8c3fe8209073643a41c881a7073e4ab41e2809d06160b6aa71c6ff0a91538634e869b19bd537e34e869b19d553761cf83c0a92f525c24554db89c213b437354d98a7606d42d054d784824c2aa6ac4e10915534e04e82dea9a3090458a54cf8fb21f6c41387370dee1522a65c3f928d71a843e5539d87661d329a0d38f0a914c4e09b8f66a5f31a74a3552f5a5ea152a7b3cf67273913a61ef84e909151676395869d2175008e2ce93410046026c97c84b107361d341db926f26254be69a094cb01c212441f2859d21de4be4a66c1f90ad54be61cd80e109220f9487792f90729532e1cd859d29960e5c38392c8a9974d040dc802d24de1242a64d0e9072207d40dc54c78e56186434d94c5a1be18f2a01c31f28054c4e46f931306121b9a9a0c39b0b8611e42ce809b28a61d341da92c90e0a4d0498953ab8e56186434d93aaa627237c98980e4a9871f8c19e831f173953061048203155952fe16086e6a97b51a438f54af8b9252baa5dd4b9196a15fc55654b98af215f454254b78922141c26454b3813652cc2a854b587b21542a59c3d90062046c2a954b1823604f2941d2830c1952be2098550930b000c4c2493d800624f24c1c003130552b60708168859f0b3c1e354a982560cf2011c023295146ee8dd871ea9570dcc6e854a981ba1242a53c3e7092152961d98750a947237c37354a18e5e4d8aa4fc5c7293b144c305549b904e2152a47c4ed0606523aa4cc491292f0f9c1ec864aa92b08cc112864ca9271aec9bc53b385ee4ecaa48c4ed0dc5523e153802f0921523629b8030a91705842b454898ade15cc65c548782b600c2910c31f24423efaa42c7090ac5520e2059392a9030d7ca3fc1f3024206e29cec71f10ee1f4c410939ca8fb08dc1f58650a8f7500c392547990ee1c82a3bc81d0ebe21dc884941fa83e1c82a3ac4ed276e1242a39c13728e308240e9546fa5ea1522a36c39f279151ae30e86828b3b49bc2ce5469a82a21daa2dc13728b5519e018833528cb14dc38753c7a78e1522a31c53702ca15aaa30c1650a6e04a2a2fc05904a551768778562a8b70824a2ccfbf28af4c341e3545587161d32a29c3b70e9916762ce90ef28a31244a27c3e50ac546a61e391a90e41513634d8c7ea8971c443a25449803a094aa1fc4371f3d50f695c9125232d50ee46f82de8b3b170c2ce8864a8731d9491f5437a352449aa18c7db0679505ea0b8722a85f255c391542d882e092c3285429a2120cf2a11c1eb042550760f580e4a643016416f459d8b3a4c829d1c13706794c8604d847926424e8c3a646838e561a0aa09c56d0ade3302a07c8770e3d501e09b8340a80b081453b53e184a60b7a9e6c54b278f25641a0496b800625aa9ddc20903994ece18186e4a75f08ac17f82a6a74b04dc1048f10a643033c06682a7005606da2ced3210b3a170c23c847d01360e6c0da829526824e9401885170992016418c82dea64312cc99053a5852206cc07253a386024d0c0fa801f01c94d1e395869b268d4e762a3938f8dfe0cf2963c72f258d4d1e30c8682a683019c035856aa667468c392532f86061ba2990c2c30dd54c6e0f58216a5f307cc2b552d186d63802446c20911194a3e2dd93a2a51b16ec9c748318b6220c2929c57d275d223e397888e9daf03cc76b48d18e722342928c533254d1e261788788a46f042410b4f718d363dc276dc0951db538363568e0c84c300fc130522da87250ea87ac74121e9485638a939ca3f70bec9a051cd8d624852146c2ed05191db607b876c91170bbc44547f183ee1fc28d9c69b265d45ee08080aca2c307c4928488580be2212439c0e910e5455e35492d09dc307dc77048dd8d4a237289bc047276544160fb9286a203013c91b46898d124412858c2ff2161434e246848b0a5a0f642ab506f81c6122a836c08f01224ae282dc4f30606039282cc72f100140b60958340a05721e43905027844609ba80cc32d06b9) (ReplayFast.packedGroup 6 0xcec09586fd2c72155ab28c059244d593e35884c8ac9b1a8c34d8b92ac8b1ac4b22564b8d8e4e84372924b0dc5592688a95ec822b214c08a56478bde1d22b22c6c72a49590e351869b16e959064ac8548ac7f58543e8520da41a2132338c4370ce12b161208ac4ac7b090c18782b8ac7716cc0999510ac730fac320544b8d62512a33fc6190cfd3e4e1208f92aa871cacaa156378f92215ab1ac56d07ee15127c9d51323fa3e4ab19c72d0e562dfab15d62b078558c612193efa7de3e4ab17c72d0e56346a476c8010c3223b2b16d12f2c574c3419e56298fa61e3ab13c25f0cbd58962f784350ad120de41b867ca9371524a4d939aa70b090c9c244a788e2129aaa3c5f5094d2e362b6954696cf2d9c5c64f718e56437c7b856238c96588602c824caa671caca99561f8af632a2b0ec53508660fa2b0dc4eb0919586629a870eac2f138424650a5834e4292b0ad1150b19584e396872b19b558462e695c6ac1f4e44325560d86ce43228a1d1430839582e275848aac131884afd54ef8b9a53bab03c6cd0a161b8ab02c66b2c070c1c1375601886e119aaffc31f224557f611295beaa5315dca94464f846e193aafdc4370cd557e62c695f78b9a1d32afac6af0cb557ce357864cabe30fcc2a250fda1fa1c7aaf7d5ef0d4a1a745ba55ef99a21a7c5b155ed8a4a219aaf5c16106c9429629290a49e271c4c78952cba5961f6c19d86f90de64acaaf4d5e90d3a1a7c5b255e999c61a945c355e1abc25742af3c56f0ae615dc54155e58e5a1cac67c55e38e321c5c5e955e18ae215d465d55df97d215b45de55dd863e1c641a355dba2b61592aead5d518d5576618783c0abaf345c2928d02abab15e462655d3979e15cc5da55d195662a2c2b68aa29147000c4515093a11a3f442fc9092ab9f57241c855cd87260e5404c95c8ab97025c04c8394ab930ccc19a803085e30bc43d554ada1de1234a56856aab8f0e7c3a655c58e5a1cac69155c38e5a1cac63d55c18e5a1cac5ef52cb91024b2aa5bd4b7098d56fe17b82a0ab7b0c0c3a555bb87221a2438755b9910e445485255b787b2122aadac7130666189c387517d80be45f29c7d38f0b1956cead9869d0d3e2daaad9cb930d4a33c2a54c5230dfe52a2ad8c23d067556be313862121c1520e35a9482a95352a42ab55ada1b60932ad5c32d07660e4aad4c32d07660e42ad3c23d2a254d563969354ab4b2074ad1c7f7078d5686104959faa6a074aacec031066639c2acdc2b1068156661ec848ea85350a437686f926b9565e85688770dfa4daaacac6f327dd51a6a348724ab270e7c3b0559182564b7aac7c79d0f46442439b86f9067d563635992c8aa6b1e743d191090e6e1be419e55078d5e194aa5ac4e1292d513e8fe930aa77716dc9dd52f78d464bda89ec023227a43bca5a944f091d52d638a86b10b92541c24883e5296944f6011852d227a13a42b15507a592541a89ec0230a5a17042d087150d621d141c3913d29b255bc20a9534ab17090c1208ac6aa6b14b438a809b27da39c42969534ab130be43725587ab0e16bc2d58ce4ab0f345c2da8cdca5ef090c97b55858c5a1c3aac1cd1d0b5634a2ac0c5c90aa155fe1218241159555f62db85b11a2d55ee0398184aaf355e462f85af18e955e62d585b518b92b161218ac4a35308248d455778e160e42abac32d242955968848851067e5594320557382563efaab8c09f255950a6959875f0de650a2ab7c52d0b821542ab6c6af272555ae31382490c99559e1f5812b2acd55a611e8b20aacf54dc8d9556587d604ac2ab55638b7a16dc672556189da1ba2aadc5b72ab5557e09592f2aaab55547df555d8b6e16f462f555b8b7a337aaacc5c10a5a555e02c80550aad5556095855284371abc10d555399ee16bc66755518d5e1b8aaa7c69d0d363332aa6c711065a1c3a4fec24313f9552e2d885b719e51d863b08720aa930c2c3735451865a0e62855c69b21564e6a011c02321de49bca28554787ee4e6c783cf0710a955161218241157d550e86f939aaa8304cc2a3552f8fb654baa8ec4e12a3954fe42887f8aa77016421055338d3e21b29aac52526a954be379833aaa5304cc7b3551d8a261232a4ec1c50955500e04f81d2a56b15bc5f14ee58d761ba24fec23d1621008e01186b129d51f0e28c861086933b942a54023a9d6170c4fe94eb06924e749d080230f862dd46838d0b17aa090ca89953b0fad1f0e2e194530e921b3c35d93a108f254fc04d846b28061f0c288851712d603923e1c69f0f86341495a8d088f871a7c30c82430cfa4bfc3e152b58c3a4ad2a01cb7116ee2dcc34d8619256b546c95a867c869353ac2e1834913fb1c4c1c08744870b1fcc43a43819f3a0e143a64349a9d6008c23583810b864e7423c809b13fa54fc1a452218e3648829fcc61717171c5c8564349826e16ec2e18b8b0d46090c1a48bf51f7e533c1f583f72806331a1a4c1370b764e842e195031f3e0d0498087d10fb6144429985650c161f7439b874d028e2f9c37686f9073e0d225c5cb93293a54ca4fec1370b861d24367939d191227f45f68fbf0e9a1f4c1cf83b70fee03941e1851703fe08243078d26870316ec2e187490d764e749d095290e9a512c1c083850b42148c5c5872b27562d2c64393f917512e2e9ce93a1026e16ec9d5952f0e5654745c58b350fa2)) (q (ReplayFast.packedGroup 6 0x39fa006c8c1001a1c9c4f8425d8ec61c7a057c32707420d1a006d3dd13ca1c5c006947880b71b048ab400d90be000c4b993dd13ca036c065806b00d200544a6800d063623648e6830f131e02bcb738ffd205e37d43528ee30d761b0432b881d093a27aa006d3dd13ca1c5c39088810ffa21f442d894d0fa62264034806700ca016c35994dd0d761b044f5861d0cbe197447f825d27b224944f08365073e1d1c1e083c3062609f40ff8ea9001a136c2e9877e93c31c2c8cb8237048219344f054dd8d664f744f287170e4222043fe894d0dca0c2ca6e874aae530a1433f52c387364b0a960c6ad25815b9e0358069206e40bc32c8ffcaa3b1abc2069392a1971234358951d21953b4e334969e8f6708743d98ed284b705b412d566b8d4e5b7aad1c69b2cd519fe34d867ea34f17248d3554b8b76552aa16c6b92859523e345948ea7371a6c9cd52dd8d6a4b7276dc1fd1db538361cd8e0c84c303ac130556b8b7e5b9a9bec6b72ad539ee395937c8f9f017c3e744c380be39ea260c4c30e7e1302acdc2b72b35515ea2b87e2856f1cc415a82b72b45566e40e875f0fee4424acd83c68c1f1774307571f8b5e1d7a331c5c50cc55c5e2df9716abe317743084bdf8db61d2a484c72717ea5c7c48485190a262eec5e497290e4a21dc41093670b7e17145ef95f117a95cae11b828505a95ca6484857317aa17149b357278d5e5c96b25913eae4704dc3f1571fae3e470ab90c05708395c7e93389090e8e18428c9c10b2325474673c910ba2161f8a28ac74b060614541ca8125037124262ee91d1121a24243a4874d24de0c240f780e50216182a4abc9570e415c76190936f825e4d72463c6cd118d4746302926724de17145ea8bab23a2243448481ef01ca084452b936f0aee1c9c5fa536f8b5217145ea8131073e16fc5ef852503fe4dba8e8d1d124cd5c6e2f0926ea23716c429281310a8e446c73c571985fa4cf2b8bc5d90c1d50461049410ae2b522465385791a013a0e7938e8302de3d4ab89c0950136131ab88d22d1d4d5c3e9809275097d5c360b28148ae1705942b39709ad6a1592b83c16506c151968149464ae0b0584953870d06bd5c0e209864aa1cf439c3ca570181f602bab7fc625080e192ab7ec5ad0b7226329aac5ad26a95beeb7d85790afa2292b7dc8ad0afe25d2b7cc70b06bd5bde2928548abab057c0d155d3aba65752b78d6f105b55bd684d8fd6ade70e843ea5495a92a0a9ab78c6bf0d960a9a8a0c33122815bbe31395f2addb3fcc753827b20195baeac995eaadd30b7416f8317054d25ae4b580030ade25ca15cc28905715b9e2ea8864a7cf3fa477782af20294f969f28e6127ce391224ec49d0cf95b9645587e2adc7101c2978556adc35b8461885af18395b862d585b518355b7e35f8690adbb1a9434f8c64adb7025c04c83969e2b026c78a56d983fa0e4aab0c5072ac15b5e0cb8372adab032406a831aada70d74af58372ada314cc38756cf8436122ab66c2f705fa1a42b65c6230d5e196c35f933b0d215b26144837aad8f016432542a5844a0a92b11c70b044e588ab62c1f3024205a2b61c1f522814a7e015929ead5f43e43254f1587b200c2781c3d929b6122272ace55181e15cc6134e558ade5aba723ce551e2a3c0c72356c1961e097c67f4f498ade298272ad6bf1caa05e47a456bf82da05bc7335487833a019ca4356bd86020a9ab5dc3e509115a862788568aba7574c2bc96a0ad730c3c58f47d58faa0cea89dc16122760d7cb5bc30504e15ad6277843cad670d941b556a78c461abc8ab8695044a5a9ab50cbb1176a15bc5de44ad89f212b27efc6eb2d421b927ebd0290e1d39de35282bc9cd739dc7358fdf1fad5ac611e8280ad5f15e460556ad847a465ab55c1fd0ad15aa61a78566ad4f1a54362829ead4b2d642b78b548a8b15145bc5029865e40a2904c05324115a8e5b08b890ada2ddab4cc36b034939deb4c8e76ad43139c2905029866200c2802c4e50a413a3e8148e8f04fa4012b4fc30704e15a76b4e8a7f0afa3282b4ec5770ade2a0ab0fd02120ce0ddc7d455e18b6a13e430155d1abc25744b0f8d02ad371a7462f569984fe09e4737569786d6413ab4ace85204a09f48005693a7225a4629b83310e1d5a3e0b092a70ad214d421e568d82ba0672aefc70d06b95756aef8bd69ff33fe462c8c730ada32127fcd5d50ae615bc6284e779ff23f7c73b568b866e0f72b44c05702815a1e0b3856aad0b047408f870e87d314d41f4568386420c7c5cd56818faa465ab3fc1230acd59f6593825f1a5959ee29d85a0acf314e42454477a1a2432c23b90d8acef59dc2b98577147159de5aa857f147959d6b3a85730aee2a22b3acca70afe2a82b39c5250b5a5852931c56724c6158ab38caab0b5e2a5ab37c243172159b6286851f265959ae30c867cacd314642335667876644fab32c3b324cd598e1f587caacbf0fe4b2f56618bba4e82b0ad615110d58deb1b82bcacbf0fdc64e55bd87f256f2b2ec3b52cb71b3c3a555bd87ee324a28ac3b52b7a0e42282c5150a0a0392b2cc31f2cb152b6b0d94acacb359642a955b98e5616bcadc56598256448aacad5950c79595e3878e538c56394a8d3c6b10812469ab2ac4030aad58e63519638aca703dc3bc4115822a18f2b1cc2432c721d7aa76c5cd29d958e642891090682) (q (ReplayFast.packedGroup 6 0x372c6f085db02d61c14bf3843f1c0606446d1825b0f1a20bc2c085fb23ee38a2bf3c7130096094c112824f0e7a1ce489b90c705b520ae3828566885b1cec30981070c1a17cc6e5882b08595efe0e48d689057176c0b5843f0b02380c41581910f06096c6d1442da26e021400c842d1b492a7e1208b708bb7176c0bd8dcb153e040c8f38212a81f1c4c38a8cfd04822c3a54fc5db02fa353a2edc5db0e221c54365c1371545176ebf581372f725efc38a8a2704821cecbf383eb2fda2a7c3658a7f0af20fd4a078a8d0a26176abf6c7030e2a1c5c9fc91850d361a8c1908aa1147a298436092c0afcf1c5451382412fda2a7c38b97e70dfe4612bf6d7bf0e2a1b2c53f85792fd22a6abf5c7130e2a4ea28d1d1a32a355e663519798afd31cec93391c307c64d9c18491e7232514a60b38564879f0f3c2948012afcf185c38b8721000a21dc19c884f0c7d5f9609b8ca0afc7029c16f57e1896a108abefc4b925315f760f28074afb7185c3f057d9841e177c30657d7a27a167aaa1c69b2a855f56383873d01aa5b6c1de57d3918e470abe8c71912ad5f3e2f7926eaf9b04dc68144e3a3ce5ee438284e301c95ebe28f97aeaf971c4438a87132d46090cbe4cd09282634a299ec57326795f1e65a941319454d8639d87130e061c5439c8099002e00a404a809b0192035c9b08695084252dc290533d8af233f22edd7b90e761ce430591bd0c261bac2ed933caf8b1c4c38a9206a3cf1c148f357c399fe15f454f57c184862ada557c56f0aee2ababdfc71511515ef6382815f0aca07c40ce57bb8e0e1cf43ef57b98e0a4fc23efd6db0fbd5ede39c850b0dc613c423357b5ae321b8abd8c45b226d4dce28e86ea8d971c0c21b866b0e0a158c279856703f619bc39c86cb2f624dcabd9c6cb23254dce033871501ca4dcc0b088a8af631474375810508cd5ebe1088612af5b0c84144837eaf571ab43148690ac4f1c6cb1357a98d5e5544bc786e4ad635d2480486e4a3434684b5856df8c525b7aa78c3a121320f0414294f0af4716ec89143e587ca165c248579fa5363a642cf579ba69a0a82bccc2432b29503ebcc85732f354bc6978940ea4671b443354aa5803648ca456d79f155a22b40068aa50e125e8c1f597250e7e1ac454883f92f355e960d68870af4728ac5528629156244fcbcf8aad115a00349cd88570ffa5e94bd18a40acd759ac96f57a5873e576453a4aa5954a1c9c5594aa5a7425e7c55697a50d621a9c5488ab1154a5e9e36395faaf4b00344569724af471accb9257a184825652552ca8307ea173485586f10bce42e4552579f915a0034b93579d8d6e1932bcdc55115355196a328030ae3313ccb8c57998ae614ac54d56d98be21d327fec1f72db13f6e29996ba9cdb170c2cf41179fb6045c7364fdb9fb609f413d8fe29fb73f6c13f8ffc9ec3077c0f18f609ca30174728579786460cf2728c05f00c63942739c2791ce55e56295979382c2159abc8c7150b821d12bc7c74924961d2abc6c5bf03715e2e39f874305b55c060239700a2a314ac96f91510aa15e2629592a6a41b16b4292861907f226ac238920caf0f4b842e2966b80ae15427c4c6ad05320e541c8870b024a1fc434a4f658c5259aa761cf891eca3b0abc2c6b50ca55e0e08d811f0b415e0635f9290aeff026418191929f13072476143cd8122023c7c4414b80760f3424d814b00f303a403c577d86060a9a057c71b04be02babbdcfe9204a09e4800577987ea26aabbbc60b02161832bbac5bb10393696bba8da503923552bbac1c50382355a761cecf03823b0a7b2c1c51ec94d5e0e49356aee7090411e8b34aee3012cad6576f940e090c47347a9807e0ac43d48260a6e74dcc07253e9807201da7a9d3e902fe05cc7a9576d845a09c2bb5c029083d454608c805722a15da679c84491e65440e27593bc8b9f4d34881442d8fe207dc2e743d187a213542165767806a01dabb2c4e12b6d5d8e04f8a44aeb30064bac5761864e0df2bafc1f7036d5d0602c8031080e5d02baec091011e3afabadc6472e815d66016841ead1700bc016968aaeaf012c129824d2eab1adc325575384560bfc1375179823245e40b45751a04e012c067916ca1db0124876574f80920502b9bcd251a0a15bc6984891801600444484e6f8d5239ba1a5c05f00c20d2a91cc34b2e6e017c91c574d89024a6aba5c5bf0bb21682ba4c30704e9539e2eb94e70b3d5d1e2e08f9cab2f05840d15595ab2e1bbcaca5597ab2e1c82ba2c1370b763d9aba1c4cd09fd5d0602c8254ae7f16dc9b854f98b8a53e2b9ec12b1ed15cee315843b0cdd5ce638485a10b4a0f9cb055737868e0d2c0f2918aaa135424301573589d61222b99c70d0ac95cc6314866ca9b7536c361868eae5f14dc2b3572d8b622072a2ed0d928b95b9e02c8f14a9bb019cae68121006152a632c9046a8f334cc3508cf089c7472c27185629fb308b413948b58132025416a88b49d7713541e8842a853f0a8c14f82330d1d39be31186909beb1b043724925924a1fda4f8c6c10d2127ae2e08eba93cb57dc2ff49e181de221401b8fd8931f18a496049738b6653a24a6c68b091524963f288d891ff04dc7df48d986420df2460c57d26dd226620693f48ec7050c0ce46578a66179c2b545d38e160d8226dc7d30e5e0c84380881d0b5252a224ece6f0cb2) (ReplayFast.packedGroup 6 0x1e26265878902d6085c70085f30a1a35046ff47898e2a04fa10eca9f0e2a08740b5813e843b03840ab801f004a0c5c0158a9f02321c4c8038dd1023636ac10e91fb1b7603bc6cc810f232a36b210ecd990e0e0d7c6fb826f1bca09ec10e87889b5b00cc9f44a9f953e38ba05bc343018602dc0f287ab1c120d446f34d9d8e224b4254fc15700da007c012870501e2357cbde815b153e237a6afc71106e635ea6a5c137144d350607992648cd303c46bd4157863200646a780851a82007c0128703062e1acc6a586e31abe1b2407293870dc6055c38286690acd357e18b8319003235046a7802b0e0e09c4bf5815906c24974c264d4d8be215926a5c019010a007c012870508b6142c07281570acd35260ca8d479a9a03c469d4d458e220dac6a14d41a2da6142216c4970392370a0aec6b30dc61c4c38a8319284a106cc19815d084200bc01683d92526050cbe28029092600cc3888319085a237c2658d4f1c521af407984ff10321dac9f48077006e35d2216c6b30e76131416183c9005a00a424986e300661c1c39e831921d24a6c0de842d0e9a0eecbf5442d83aa4924b8c81fb1ca210b46a08e291be20f3470580f3099e0bb43bc4d419c2e38546ce8d811b5a38146f68dd701e6133401b82ed043e357a216cd4b1a8e35246a08d451a7a133c04982ed2ca5057638a87130836509439d87070e7a0c6418b86b30036005c02c80a905ba1314276868b01ca6124bbe4033885a38a4c298e1100665fac21f87130e221c5418c86b3284a106c28384b91c060dccc2791df02ba20aac27c7130e7a1c5416e88d12a75612e9a9935105b900cec279853085a10fc38987030e7a1c5418b86b3055238447148d4f2fd6106cbe2984b0dbe017424984af0036005c01980591ad238d4710868f11060b7407484d9054e075444983b105ea382ac29d85308a238bac29d84f1a9d614638883731a855fae38897ea91a300bc00e88d0b09f10fc18c8085009261366c5984781e238ba216c42d089a38ba216c43f308e44dc2168e113097014cbe2442d89ea10b2c23c6b309ea1b8c21f873b0e261c1c39e871506320c5c708841b308e131416e868b284a0f6427691df0842006c15398499ffa44f2c23c73b0e261c5420d8059098a0f6421046bd8e2a05ac09f821306e636ec0bc8d7a85df0bbc35e57318d7e5cc2007d15f0986003c21558459fd2400413d8e84b08704dc65250e9a1d207d41c85841841e1842c1fd6bb0912600c387583d83ee16540dd5623ac46093a510ca21040a080c5774a2194560824510583b9e46392413e8f1eb07304940db4af1aa8a2bc2c1bc6a116a50b3e10582cf0bfd60d60829833809a0212a71c13729c6448ac12c017004e60924c0c981303e2662c0ed661303956e634e95b89edb18747b65831841239e2c0ec6210d8e4e84c0e866a92b704dca0f48d392b6234a500c6a10d3a2802c17c09f026e074ac13c09b0132025c1ca83990e861c342d257a3826e5e8a76ec6b5304d256e4ad894b12823b74489582d88e24d1a76ec2890136025404c8097013e3b7475f8471035a24d2c0fc511303d262e2dd85bd0b6e262c7d189aeb05716bc2d589671f4625d2c14c12f2851609e2e484132e25264e396872f12452636c1389930b562632c13c5af0b6a272ac12c24d2be95bf6b7e89a70b5e262ac11c37306bd60862069272906f11c434e88370b15607e04d809508161302c0ec6210cda034c064913f2ada1abcafa86e30dca455422b8561218e085c0d155258d625492c0dc2ed0f9d445e88b8590a783026c04c93c0a9ef16dca7b4f0f840604bc78758198b6e1cbcc0bc2092b49605606a80d3077922362db888cb0271abc37258118d660e6c16d580f8132025cc06c3b328a1602e076849709fd602604c809707360e52919c6292465601e29985a6a3b71ad48ed58058a221d0c3a0840b0992194c8ae91cca97f1d0436094bf13e1600e017802d066d600609c815b034139d62e484131cea4b72bffc72b0d3a16f440e4f938d363e4aa18d39b2156215c3799430aebf16dc2dd8c26a53700b429c929b2ebe167abfec39b05860bec1cb81f501c95fee39a97a0aff316c42db8c30afef16dc2d88c74afeb00c40da95ccafe7188c0168299066a4b0492190e909da06d424457f18132026c92157ef85320e6c70697e785ba5efe07f80acaf67189c12492dcad67179c3a4536d864a04b419e536b8b6e20728f3c73b0c2510b66a7842d1c512a7e2b284ef0acd10b62248e1881e3380c9b6842d01e2479c91b49fda6d61bf431f45db8d425652078c42d0bb606644fe97bf02d61c446a78da31be600dc08880f100ee1d9c3c18a9f02a14d86383871123f64764b5949fdaf7e4db421685db0e061ce4382843f0006479c2b3856509de27f40cc8d4f08a611447148e1102164d8486097b30dca4764336543b822205424fec12b0e7a1ce40d08103226e5f9c0428dd1002e01346fc8543287627f2ac5c4cf085d4db621685db2b161c149b657ed8e3244d4a8957eb86d6380abdfc42d0bb6562e0c78e02aad3562cab48b82a81f05840ce51f78dfa0cea54fc34306d527f64fe87130e2a2a7c56149fd8e261c544fe442d8bb604ac216819d034a1c440b0836a885b04dc6e5842d23ee176ca0781911c05503ea0785fb0e0a159cbf591372f7d5fae22d8e28a3ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8a0f3c7110e2a0dcc09f8d5f039207146dd94231b55061e18c816b05e61c440b583730e2a1af409f8d5f039205bc6dd81ed1b310576388871502ba05ac1b9813f0edd0576388815d06e6380a0aec0330d661cf401d823705ba02640ab871506320aa40ae81870286005400e80571ad203a48db97670ece079c9a182ef249649f2177cdc5038636ba0f3c49301d2023402e873b0e2a1c140f38e071b8a1ffc0ed81c3004636bc34587f11c56389c17a84df1091079e36f874a830f06540c382ef0e2a050c00a805703cd0bbe383835f2ea636646ad8df71bca03a41a282f083cf1cec0f7931f042e14346b1860b01d246dc27587fe82bb00cc359873d007608dc16e805d02ae05746c28d510dbe03a4bb38d8f0ece079c6b891610e91079e04681c31ade4d0c6be81db05ea212495184df1b061fc46c4415d8d661cf401d823705ba01b40ab871106320574701836b03ce5a3436f80330d661cf401d823705ba0264381871506320c5c441866b30960bbc28591df029e13fe13d8de885df1c0c3358715308638d470c86591bd1079e04c8319062e138a0aec0991ac607240e28dc51b5e4d0c0f581b9263637fc05cc73b0e0e1c44382836b239e0d94a7391d8807700cc01d8d911ad100ee05c8d9102ba0afc46887131e1200ec0ab8319062e0aa417781e7094238420f3c0f30e221c548db887302d61ddc1b9932503cd0bbe07987130e221c5402c8423092646dc439816b0eee0dccb4481e79abe206c0b784ff1b32132c8f940b99b22057415f88d102ae1c4c38a86b305521e2405c984f00b210fc21184930a22358c0b9c0e9236d02e6389815d1e12364401d831700660bbc05c8d630dbe35ac26f84dd1ace397c8e540b980660bbc05c8157007605743c48d91057e23441548173236e124c0f387ff0dbe458454f8e2309be387a54fc4d90936384a3ffce0f0936386a177cd911ad2055c0ae8789055203a417791b68f131c4438a816b06e64c943b7cd5f02fa3802177cd9105de35a2179c71106e6356a177c4931b22057415f88d102ae1c440b981e71c42126c7078deb0dbe384c177816b06e637e2177c03500ee1d9c3ff82ee83cf1cec38a8705004505ce15f87030d661a4436f8e288047122cb05848f01c2008c0db85a082bb364401d805d0e7a0c6418b86b305520b746ac8099011a03a401a8033079605ac03b91b70ece05746ed86df02e645846f18dd51bbe126c26f8dd909c247cc6c981e710920bd41798dd31b9e07bc034931e82bb36446ac8035006603a41e5816b00ee1dbc40d82a9236e124c01d87130e2a0c6424b84a11bb237541ec815d0846375c02b84cf1aea14040e285f32636369a1e5c7112955057603584f51b22356401a86b30e7a0b7404c803b00da0c6418b815d0dc63774bdb971923e6377c6c984d10bea05dc6a0415d89ea057201dc317007603bc0748db52356355a01dc03300760f2c0ab87130e2a0c5c15487891bb6383c6e291ab057e016454f8d6311a24fdc8db47898076055c38a8d611b461e246e08d5d03923e5c6bf4789857e234438987110e2a0aa402c8423092635546ab8789236d3556389805904a6008438a82bf11a2108c249815705522a7c7cb91b71aa200dc03b876f103636b40e08d549b5b1db427f8d67043b132c0fb821c9b471c546da8dd51ab207246ba8d9f80ae050a6b0c03b0e261c541668dd500a635841ec97e09ac300ec1668dd500a636d46b081570e2a37646cf8077006e050c6ba4d9f899a1dbc40d8ed71bb900ee01d8d91859a37826b0c7111b3d222e027814280770aa418b83cb111600ec1f581570e761c5435984c91b22358c6ac844f057e2a7c46880770ede206c3b68d671b4613cc6d68d610912166c6aa81c11f2e35426d6c4952e85368e3818d6b0d22134cb0584ff092a35826c8c157055200cc01d87111b22376c94087750ed601dc6cfc16b2955364601d8715153e01dc3b481c90ee63e5c9408d84953f1c540b58179264a357a445c03b0e2236d46e291ab089e355c94087750ed601dc3c4c16b06e636ea1e5cdcb0dbe1c0c18b83cb0cda37848d5822325260154281cd690392362a1e5c3cb26a237821e5c17300661b7c18b8de123560afc46883cb0a06008400a9292879749d470897eb1c6a37a46f88e1906860f2c26e888b0cb2428a281c6df0d661c0c0b98de1057e1a4418b91ab11a2017415485110a16122c10e81d51c2238d46b48e211bd200ec24d84d9288d05ce38981730a06517c6f045038e261c5400d91f0843b1c4c39e83190d66237c8ef80951e1505ce35985110972613c15f8de082af1c4c8038de1153e1c440b98373032a055c01680190e261c5410e91f90842144428180f301de3712281c7150e2608748fc8019005a10842888a9f0e2205cc1b98195087e124c1b5834302d604640ab810f0f124fa43b3876f0f06206c0a88d911b3e17ec281421d82ae1c440b98a9f06e606546d1821d1c21368e0778dca843b1c440b9836b06860dcc0b58a9f032a046c08c8157043a1e26388817306d60d0c1b9816b153e046c08c81571b6200cc6d091e327d1087622893e90ece1e0c6e58da3229a36ca0b9c1570032007c0128319043a237c0b980f301d237fc6ad8507015905ce54f81191b32055c18c8713200e374401c821d003e009446f87891b7605cc087920b1b59) (ReplayFast.packedGroup 6 0xabe1578ee31db20aac76f417d865a45020bbce8302ee3c040be8e4c82ef05dc0b88e449aff5a7c3484d7b870a113c74e4d79ae365ebc072428d9ea60a326bbc31f26dd35c629594ae9adf16ec09b93db0a9535b635295049ad710244204d698d6e19426b3d0dd2b4d358e35682990d29358624092609abb16ec2db8d029ab71cb4b394d598e160d726abc4d103d221226aac309267d354e25a95989aa3046c0dc42af9aa2404c1578fe29aa30ac41568fdc9a93088c9a8824f2c4255b26a2c0531e29350e1a28f269a7711ec35592909a73033c1374b518446140a54fc59503712346ba9914905b910ae026916c801f133c0ec8175088e10ac005800e885705d422381d90855224626784412431222e3118650910717343a4426584ca2244218482f8922122c2e185a090570a9c9e482a08fff199c3874121866204841ad877c8fe31994387477da792393c1cc42f589a60bd43be47ab8caa10ba215c4c308551e260fa96d88f074d3415347798e7e1baa3bbc1f92d551dbe3c6880d085d1af60f28582808f03dc0f5804710361e320aac3e10879001e003800902a919a66638d2f0ada343a32cc065020a03922c1c09105da1df2281c3dd263114060f791dc89ff20bc2c143e589d60f92257c4af2ec9137e403842e89974b6446c442dabb24c34ad843c981ca231c8f4926e870b0e1474a844920e50e1622084451d45030e39580c2868b5744b4e95e70afe15e454d42f38aee15f467e42f198fe15bc6364235aa360e1411a42ef9d863ab2146cfbd1cc205dc7a342358c2e198210ec17702fa05fc77f41e78a6615920ccc39b21d1065601191c4830f04dc639415d968a2d242b78b5082af40a41af414f825e04dc51e40c38e5a1cbc61b40b79d623cba03bc0771e6a126c75a407789421254759403b899a1de2011c023007601dcc288d3d1a92008c6a1807780ee00ec38880b706e606646b880f11b8d02de700866900ef00ec0ab8715063248bcba781931b7500ee01181570e2a00ec1a18d4501861c4401d834306d635ec0788d9c8077055c01d8077029e1c54ba780b6829f00ec03b8319029e02040a9c6691c01053e0ff803b00ee055c38a819f018701240a1407783fe008cc2880c3034500ee01d81ff02ae1cf438886b306e60dac1aa835100ee06740a7913f3095053e38a888a80ef49746c5925d0e220dcc0b5803b06d60d441aa8069055203c46d080771c12017c0ec8111110a0b0c16691370f0a1e346f78ddd087e1efc40d8091043e0bb4147828d00861d4c6d883c9029e389407b876d03aa0874716414f8cea1b7c28894d51c6619ec70e407b8e2647ba01dc03b00f6030e01180b9b0a205846a2407b80760c6404080b7032235ec01d8319010202dc0c8807a816f1c441b980b8807700ec4154047899e17ec2238500807700ec01187070e221c5418c86b300d6011c1b9836b06ca030c69c81c91a764da40a78705016e1b8a0a7c06b0e0a492c95340c38076011c92e8502816f492495340779aca07246c3404783fe008c39d870706321acc1b08d451ab607246bd8049010a38048cd845b08b237fc2648df90bf612845e1403b90561c1c38182cd058608d401186b300761b8cbd88d4e80771acc01181570dbe353c03580950e76011c89b845900620f7c25f8ec6806737740788d74804701dc0778e030e220dac0a7835306a20d0c1b9816b00460b0c01d815700664fa43b3878322de02dc3d580c304f6453c0a98d96816f1c546ca8885111635da03bce030e220dac0a78351016e0d0c1b9816b00460b0c01d80391b7236dc13d914f22de1d9c03b414f816e1c44701836b06e6008c161803b00da055c38a814f02ba222c0ce415d868605ac0c583551ae235e46be8d7701de0bb43d5414f816e1c44701836b06e601b4095940e816f1c44701836b06860dcc0b580230586025401d81570e0e0c641548195031e05741078187029e0d948ec84cb0a1a03c46d080b71c12389408880f31bde0756048981a829f1c541a884ff029e5c6c8fd41878e761c146bc8d6d030e35bc0dc94e72f724d820c3c21f068645cc3c2878b0f7e454c14681d482bb380c3888373031e06541b5834300460b0c01d8319055205746c38d791ada087c0c341d59afa0d4493c8d76830f48dc98d81d503de35bc9a28d7d0f0a1efc146415d9c061c441b9818f06d60d0c0b58023058600ec18c82a901e237bc6d0821f022202dc0a687850f7e48dc98d81ef1b620a3470440b99abe01ee0788e0080ef00cc03d4023807600e4019815d01e6061c03b87670f06008c6ad80b91aa203c46b240b98e220dac1a182f3031646e46a981eb1aad008e0ae80f3006600ec01c818700ee1da43b984f50d661cf411b82dd02ae0aa48db92810926125c1788319030e00cc15481e702ba03cc01d803900ee1da43b99281236e1d9c3c186b30e7a08dc16e805d02ae1c4438a836b0686008c05c8143031646e402b8dc11b3607ae0ec81528173061c01982a902ba03cc8db8497092600ec01c80770ed21dcc94084f50d661cf411b82dd02ae1cec38a87051afe0bbc6c140238926023439d87150e0a07240e280b9085a36946e087f126860f646e48dbf004613440f4868b10920bd46e640b9817203c46d840b981324d0c0f5931b017206e2178c73b0e2a1c143598df91bfa0bbe1ec80230d16)) (q (ReplayFast.packedGroup 6 0x4d0e2ee921aa2e3023c2c484d7018d367e87c8d9e82af45c40ab4a99825e04dc54c44d989b21d5a913c12f244d4cfe24b84cd11254cc62d881cd0f3a1e648849115271d4c9e0f796d8a6375ddc109860ca63314ac2b2530d8e9a0f8c74e9366a61306140398b1e93a70f0c3fb87f90fa621e44e952f18b7604dca9a8e308d9704bc36552d9aad64a240f3c5d503cd4b4e1cd9244a5a315f49b852af8e5e0e8490152a3a2124a8a956c22d2bd54a8e0c387e2846b1c5c11a5295a52a028294dc3a12ec14a06c1c910d036d49f6190824120d149e62dd813726c53df62dd95389ec730642b78c1c9cb71c2c198960e90f73df47b18f751e7e21ec72d4669af921a6c334526599fa1a6c680525b953a1a6c55052518e82192a922c74310c948ae8858e30a44f04dc5395219a89a320a905c137025e29828fec5d5293d47de09b8c2ca39f0c7c1048137074258aa432c5330bce21927a9cf531906080c5585189810e4f92432d1cf10c90b8e1719188a3e30e6c8549507185a08dc190947aa3d343040a451e399823f8c65a51d99fc6341a8e7d2890ac947160d392d2a3731b04b5951b7985230ec7f18c44a3571c1c3868782a32b17bc9934ddf9bbe16928bcc139027600c234bc6290d2d12be2e084ae9d3b042c74e400f81ee003a0f5c17503d5456ebdc97e89f130e6c7c442b98d3e0ae2739c27f1ce5453635394daa027404c89f51418b764aba895c5b72559146e28d8d1e9b3317cc6cc511d8b925952069c0d32fa943b60c490eca1d308a4bad50df81d25d9a856c18922f101e601a807893e31a9c4f8489b8b82226a854c6a924b5428e3539780a0fb0234bae41f38a565e1a0dfc1f3037d41ce08097de8a2b0ed428a506b8d665ba2834c69b27dd2e362d98b8ca0c31a6ca4d4f718d423dc2002c7170009411634f9630a0274f74b25500f82e25afa805c6252b5d3fd62f694529fe30cbcac24fe38b76540a03ac675227901be03780749fbb038410b4e9b81fa4a623fac0550fe93a4e09e813f00ae55ba748c27304e20d0c17087ce953f07dc08d8a9e9af7166c86c43859af60e14225844708863a4a6bdcd7b1d2211442268e9a9d2341a42298e909af735ec8354fb1a80241127d6c5c70d6a143c20584be9ea708141048a789e6b200440e885310ee1c8437786f30c76448c1f5812b0aa93cbe2da83f90ade4bc224cc56f0a4a21b49aa88390932162a780c6ff06f93bfe2f385c11f3e13a444d4e3d8bce3e743a68e3d27313b8e13893510c4e193276fc6af26e517ae2f5926e9db316dc3af4891901a224276bc13b081e1552761d35307213ad6808953f23613acead5832d07665202758c5b1035a5852257d56f095e226a756c6b925913aa630b96269d471c4c9f94e9d89ce3552710d2e10a56388274ac6170d42437cbbc4e839ca2083c10888c70e9139c6278818d88ce06342b44e5f8e2a4c22728c5c72a613936209956c9c6b029c23b4d7b9af641f2719d559244d38c609b85bb039905a61ae81689c5b027c2de90a905791a5e36892910d2e1ab48584e2b8c5218b41534e2985be0b541cd977c9c4f102c9fa4e25af6a1baa711c52d12021c5497085d52ad64a14bc3811b265212bc2b2861122b64a242b1832d1ce24c02710d5db0c19387ec0183e09c3b159c08c92629c371aec32f433f86420cfa70ac35f06c20c14bb64277860a09da6cdc6171b350d1e89583469c2708b4b4f4e0f8e324692445c6a91115382e1208dfe9c13179c9284e078bce14cc9674dff90021cdc42987db1bfd38163518243109e1f4c6ffd1f70c79060e02f805d030537f6639960d14e537e6bd08adc9be346d49204def8e160cc4197939127e937b66c18633220e4ed26f5c52d09025e7c2ab4de98bc21b6636c87489bcf102cbc24de58e2e46126f1c5650ac605949984d8589d636126efc1b7037a07dc2cf4dd9860a493a41fc0cf107d375e250849b20c1375626485c3092213026e9d21b0e99373e86284e108c11ec6607820b17ed138627084888933125424c87b09b9b1d7c37a863a9b970e6c14c97f329913726325925b0c4a52da6e2d2cd1cf1370e027917a9b8303f46dfc04f015936e634a82dd09da4efa6dbc6ab281936561208d95068136ce24092589b6315bc9594daf8096021a6d6d6370c7936ae0fe913e9b4f1ab414c839b05b90f9e1f3848e9b4b090419091849b471ac48534cdb8d421a6c66d4da18d3623b26cecd9d1f5a3fd42fc8ff09b3b36746d0827b1f6217e48074da19cd217e47544d9da7a6402a4c7c6bf131d1b1636292449b370fe44d549a5882a26925bcc6f521590f266cc87171a260f2489f49d18a564b7cbca8551027604e421d90291ce10f266cc8b191b32272c38b8d13001a36746cd86990e3236645ec83bb0772272c00689d10d461a845bc8cd52f9e237c88e83c89b3b36644e587171a260034bd08d9bae4e34426ccc9d12385365e101922a9b2b47f431f4d918c5610ec33549d18d8e27426c7c6b905aa0b7c3a1839b291e13126c4c4c9098a36161ec84909a3f08443084bdd8b7636124e8c6c10e2e344c4e88d1e96fb034493383bb0bba1844b1281610425274638b871917ba17749ce8c3524ce0eec1cf866319ee27444ea86f32fa6147c2dd8eaf16fa0c6435986ea9b0b04c44fc4d83805a38c2259c4e109661232557caaf2f85) (q (ReplayFast.packedGroup 6 0x4af446382d500fe4ebc72c4867a32e1f6c44088670de21c82433d1970fa244540d695f710cd23de3978cf319fa06b458782411c1621c4a6d9264906304dc9698e410e8604ac10f92df2a960b144418831046e0b2c8cb87d90fb61f4c42388810fee23dc4d69127073e57dc4d449ad9c8200344d789692a3633fa4d4c20911f3180427a923091ef04dc5e788fb11f2449c1cf89a8906304dc3a1812b043e4b7c16288831c824b4c4188bcf11f623e45e688f7041206b43fb8925078e0e7c18589a9adb21d2c76f88c690631d0432d883091ef1f943cd8135026e4b4c720874302564b7caa582c50642220c1cd82a9179e2f3447b8209035a24940e7837f073e0e8c1d2809d050a5b6416a8dd30616173499f83c6906304bc09b812b043e1c743a192df1c8220c410a8a9b06e625ae1048fc0906339043a081612be6433c2f89507029247a422c86eb246e0672105c8430fee082c418912e92d31cf43a0937d27261884b494831ac2217fa10fc831043e4b4c720874302564b7caa582090e4a4eb443f839f108e2792418c74302564b7c1628e4125a620c409b81ad19e520c609b82c525a639043a1812b25be552c10f8831073e0c843978cf30e9a1734587872528f64ccc43b82410fca20cc67e837f0b1e0a1433c846b24863402418c8d90fce1e0e43c8724843f1d0c09592df058a3904969896b10625f942b98cf3135e06b410f887111b21f9c43c8b0f04821c8467e87172e4e33fa10fc8310e8604ac95d92df1c825f942b9812d026a0b149698cf3035a26bc441871d2ba605844b5839b073e0e8cb6c874b0376087c0ff81c9077e067489b8ec1020a231a10fc2a925a63904aa58cf3135226b40d6874d0b9a1f04190872f039e02743c183c72b4a1fdc3e987e51066087a3c1ce4125a633cc0d6954b0e5e0c2c3c18fa52e564b1a3c1c30b0e9a173472092d319e606b4aa5839b0e7a25a495c943d0fd208dc41c82d50b1a0c0c29192bd0f0525a6185828505aa08dc8cb87d1222a163c33c92bd1a011f06190872f0f3a1e643d19109222a461c39b821fa32e16342c7837f0a4e19e410f87c0906339043a1812b25be4b4caa582c5055215bc2bc8c9f12d204d410481ad2b0a24941cf83a3074a1d342e6933f078e361489588310f3a1bc48154d85861617349698c9f035a3904aa58321013a361430088430fa61f948cb972b06fd361604e87430e8213d42518c91257a13246c284c4a67f08243fb87fb0f3620cc423912b0b1e1804076933e924b24941e155858e5e60647d28737258e0c2c11b87a3050a0b5404e912aa6c3404c65252bb82561c74720874325764b7c1a252bba576082472082150e3a0dcc7de52bb825639043a18137025e4b7c54d42c582561d0c96f82c4923f04bc532488fa5761d32162c13707361d0c44782c5123e3904613820926c1536e1cf92bca6c34de49d6491fa5a60e6c612872d0e86223c7208c27058a5fe499993611816247c614869b0d8247da9b0c209213a21fc9d68847073e47c6afb9410923f0e6c490891f11064d84162873d300a30649be869d23ee47c43119692858b1d0c1cd888f25a63904bfc888302561c743a092df26c2395409b891f184e2484612920b04121cb457082c52b4a53dcbd0830b073e46dc372937d1bde57acb93969e858b0e6c720813702561d0c96f8e55058a30a4350869b1ec647dc8ebc6c12a490b161cd888302561d0c96f93611c8204dc90581611242247c969873d0e82475c8fb86232d2257cc162824b049243d4348803109da11fc9b451d79caa1a74c028f62910704dc3a1871902564b7c39088831c820e6c3a1888f184e4b4c10497f906861d0443f8881108e1ff489383c7073e0c2cb6c8dd30b9a475c300488f825604dc96f8bfa9107390496994db2fee1cbc38c812b0e3a1d0c44192df1ff204dc6348945129206b4be78721111e21dc1cf9585103a5b643a5869b118e237c76f8c6c910704dc72092d329b61d0c441553f8e865642a73c7410d8252fc85e868e910704aca9f888329ce4b7cac2c39f257a31c2441c7190e3e21fc42397f725be31ac63885ff0d82220aa9fc12b0e321c7c43f884710ee1f94bfb872f25661a6c34e953f2b0a06b46348c5d25d631daac2d7f72ec20e7c96f89e518d554fe09597f70e5e1c64959871f10ee20cc3f2832729ce07041cf97f706fe19e496f8c692a731d342e6858ea9cf1c64a73871ea9b70e84a6d97d0aa6306b458654db8742536c8ce550586d6067a8cec8772339539e43b94db8fca0704bb054c989da1222a55d0731c51526e1939481867a51363ed888123393906720839b2899514e8609484a89b1d0ca23c5dd0e9a4d9c9a2c1ef1ba53906b308e408a53177c2944e419c821d0c0b08167268939062ee94470ad105d60ba8e40a88f1d0c30585650a3214d493a5425835a04dc67d5399a732192aa11c1ad15315036016801d0285500637890b8a68b177498d401f802a007c0329344a7ef0c7490a53d3ad22485409e93d320514fce6278c53035a546c34d92b918aa315c9f7c2851ec94fa61e49166a7b75ad40a453d387ae5e529dfd6850fe94ed60d6922b826e48aa9ccc9e70496194a9c7d37d2c1d4e1e0d6963f0fc513fe27f878ca6e701ac233893ca6d34314b5d856682af03548148156a6c704dc6175361826e2e629a2c1430341) (ReplayFast.packedGroup 6 0x4fa20b9c20100721f8c3e8918706420df41cf92b90fb21e8488a803f0e5e39042d8912303a202742c68173093e54e22c6c2850e9a17342c7846b0cf2490c65c4173840200e43f187d1230e0c841be839f222a39049698743304205cc66585252bf105ce3a187410816372201fc03906421cbc1008e4125a600fc65a8d110b6206b43f191230fa21f6488a91870f420df40e8839f0e9a17342c6858f0a4a127c67e924719bd00fe01c8e4125a600fc0b98c75243206b44338aee82e700fc350873500720c841008e4125a60aa43f187d70fa21f643ed87b9230e1e84440951b122e344c73c81ad1646080c1be81d104820efc0b98282922f080401c87e30fa2461c01f869b0d4239049698917035a32ac68a80f319a9245e19087eda6f60df2079c6bf2a4900fe01c832104024b4ca5091670b620f2201cc2011c824b4c1cd97f9007230c43969477007239041cd87ed007e00e4720839b0e8660840798c3a8fdb1fb461d86a10d36307448b8c3e8f9b09843e69180922f00fc2958e41007200341cd892704021d0c39e92df0aa20fac20a8403122e5a0c9e9828b0c525c3408c9708922f0e6c8b386ef1b2a2b923f6c03f0a560e6c720803925a61d0c2a894af183a1a7461f862329cd19de20590a8807f39041cd820100724b4cbfc8c271ece3954618872d0e8251dc0798c3b300a3d8c34e803f187e3fb485482cb1e0503ce1cd87410d421a6c60e8c3f0a224afa01fc6a10d3a30ec33b8c3e807303cc1cd803925a6080472097f9007e15bc3a087ed18561c5c570951b10ee21f48b391a90fa6216c37e830b068209e470d86e48fdb0e6c01c92d304023904bfc80f3007e15bc4908741202500fe104803e81e700e4969839b1c825fe410094e917f503ae1eb96b480734b4c1cd8e412ff208043a1873d01d62ff439687ed0072505c5ca4039a5a60e6c72097f904021cf43a180eb17fa1cb43f69429122624441548343122e300c38b94bd0e3e4d7443b887f27ee1e6c3c888470072296c96f8139027620c44f3863118021a6c6024039840a06140c081cd03a6180c0798039112a128c94a49178e7a1d0c1cd92d31c825fe40758911122614ac96f855100ae0fac9e986210c523004aa18c04906314ac96f979522f20f5c2a847ed92262444295857d0af24b7c2a88a5b17ee0fac923982107fe2fe460091790d4251acb2c8c031fe22e52075d2d307363904bfc820104121fb401fc03f078e46ec3fb86f327bd00fe10489d305ce0c2ca14839b0e820aa4392946910ee21fc11b879b108e07340e994110c06078404e803f01d613d426884a3112624646c786e68fdb0824969839b1c825fe43a185790fda264c48b8947248e6084185891d12561a84ad247ed84120804418830b0fda0f1a418c743073615f42bc89a927da08241008831224e1fb63fb87f90fa61fb24d4c52b0aa20fac96f805714ba04f492398210232297c533946b23d629a24a3d2d307363904bfc8743013202544c9891705aa491cc108237123a24ac3508dfe90630e7c29587430aa24b7c969839b1c825fe4100873d0b0e20c44a1c1d3013a220e09c839b0e7a5a2c3fa9179269a0b52418c79d22121fb643c941e8f0721fc3a688470b9a50422fec5110991161e09d852b2f2a4f4c1eb870b255a45e225ac2050afa39e43c1879c8757040c8cf42c58dfa1972145d029006218c490a421f802e5daa100c12b0e864b7c4188e4125a6087cbfb82c506421cbc441871d026e31a44a28949174a06b41008ff912d231bc38b872110ee1f94419972d040f23641bf839f0bfa54e2100c21f110604dc5d292d3025e29cc4a4894510620e6c39e84b50a46080463886230cee494438783d9205250b4b9a90c525d10806162821f1c824b4cbfb8831026e31ac6348135025a12d410385270de2220c95581ad025a04d44a18947064223641bf839f05da0a2cafb87550b1e1fb441988430bfe08041d542078a4e1bc40d68943128e0c84397839b08d6161c33b8c7108e64aac46c837f0cf20a2c9b887550402081c2c14677a1ea3fb225ac21f025e04dc5398883174a058416292d318d206b47208c6b10625fdc190872f07361cf44d4969124a206f44da8843096a1f9c3f487eb10721cdc2c685910b9a1d2433b86c118e119de4a489450cee218cb9389ac8bfb11ac1428679248631c225ac1ad1286251c19088d906fe0e7c17695f70bfa17fc07b820103920eac3f687ef0f0e1dfc44284f7099a3ae462d84b51e8526d63f2883311b226c6b08858c935318543118c71135218844d6c71718dd26a639790b510c61f9c41a837f0cf21642418c1372a7e20c247bc12f14dd20c610f92d3058a31b463481ad10621a6c6388aed10cf0904a6d887090635e84576421f858a04ac72092d30e864b7caa58137106223dc10f9585035a33d4bd08b0c843f4b4c720812b058a1d0c96f954b026e20c447b820910ce4b4c720812b058a1d0c96f954b026e04bc41888f70412087ca11925b29b62492433cb0d162206b434d892529b62c5210fd2d31c8204ac162821f0e864b7caa58137106223dc09681350642219c67a869b0d4209046f28cf9199233dc3148511297d219e10492d31c82552c1cd82a9035a24941cf83a3074a219c11b8241136626d44db89b12db21d2c3a681bb0b9a4cfc3e083c722560c2c13f8279013a)))) (q (q (ReplayFast.packedGroup 6 0x46dc4a1882910421ff43d1884307860f1c0e9839f061602748f882d50ae24d4caf58a6c928714943a0854907d6194a3e0c347030e082401c92d30e4e0e6c718879d0f321e8488491150ff60f0c1cf84a32bee57b2251d72318710d1e0c382091c8200e496987272afa05cc1cd87430e7a1f041a38c3915ce1cb4251821514da0dcc0978f1112860cf489187d90f22080460b9821248e31143508c22928714ac18e831f173e38540b2813d00ae49ca251c39b0e4e00e449d852b02e61d0c39e874125be15444a1831f173e128c10349438e864b7c095852b0aa24b4c1cd8727007224ec49b818704123904abe81730e7a1d044a7833d173e1f64a2c87a10616250a1a3c73d0e8639040b98727030e082401c92d32afa1d0419089471a42277c58f89591556253c5f0871b04be0e841a3495986421cbc3a1812f2c5a127c891839f1966608492392bd19b634724a7c52b129d251e0c381ad04121d0c492839f128d253e10392df094615424a3c74d0b9a564499847c1830e0824720803925a61c9cabe839b055233ec4e289c31392271c61781ad124a56141cf83a32db21d2c3a685cd09e64cc409a812d0f82073c04e92bd118e343c34e8cd30a2e161a1a3c347078524663e9820a858304bc4954187807239040c387271909061e0c392d300721c9c63e418780721c9c0c38c730e860b04c108c591232104c63384f9080e10641cd81730552301c0d68c8d12ba25849698af3093e29ec10392df175a0dac8bc813904be09240de8f771f22425c804917b05a9246601c8727030e31cc3a1927285831c9c01c818718e614ac3a1855100721c9c64589190d36323c96986c10e821b9437182c1217a1a4a48cc0390e4e061c639872d02e600e464686170a560aa460383211c824b4cbfb87430ebe53d4ab241878e4e061a41ac1ad276a5c8c2fb96490fa1061e01c82a9180e06b429e81870fd223641cf95f72bda4a8c41a491792b23daa441c2050ae2446a433c1bd037651fc093802d01c210f42b545878e861d046c4433f83ee06ea0b9ce4100724b4c393957d0e820aa40b98c0718fa32143978321035a161c0c38c730a4a1fa41be839f2bee57b441a88392212208c19f8549046e196c436863919151fa63f387e910461e8441c8f6b1c6217dcaf647ed8a4a06b43978d5b13f217dc6e2458780721c9c1548173180e4b4c63e81ad06421cbc720957d0e82161c44391870fd9161e89f839f11b21fa42c38c8f0da21d2494885cd08d628422c3c69b0d3a322c63386212e0505ce720803925a61c9cabe839b0e86219c48b852b0b0e310449b893b041205cc5cf8fbf28b21f6418589190f4229b40e992df013a220c2a841738e4e00e41cd8587122e24dc49d817314da14ac39e8ff125a630e43968e4118820824433957d0e8224641a0833d046e0c7490a8f130c523114624869b103a53dca9a87f7073e074c1e3874b013a0c2c71449198fa61fdc9bd912e8b0f245c4338e4100724b4c39389190b0d24ae88598308b0f00344fa8d17035a24845f481730b0d24867df91252535245e4338e4100724b4c393957d07361d044908c41187230bc49587f7122d24ae292872d0fa6208440e83410a920fac31c93931889245e104891692431f8c3e887d9222a461c3d088f9035a345c48cc2090fc61f4c3fb8917a6f60f0a47cc8d927760e7c68b95d72bf1219e720803925a61c9c1cd8743025604dc2c682092a7e4d8ca12937b1249163696f8d028b0f1f8c3ec87a11cf2080c456449f840a04bc3f19629040315ecabd41738e861cf44e84039807e00e410081730af238ea103c52b093d05ce0b9803f0072080472092d3073631d40d6894f18ea0034bfb843f06421c743a1873d0b0e081c7fc857f14ea2744a408ba6840f0c843f188e30fa21bc488a9187040d161e64087170b0e15fc471458799021c5c38e8a7511c610fc7fc852b25be154409c81bd096a159c8a890ed1f1e112c72e44b587ae465421e449f8aa25e54075978882e700fc01c832104024b4c3a087e30fa244548c3817322ce1bc41e485b1035a081e4d8837c82e71f8c3ec88470af216dc104950928ad00fe01c820125a600fc0b9949b093e081a251d3ed0a565e54953858708ae1d1c371449f8a561f8c3e987f70fb2211c3d083210e5e1d0c39e85b70412449cc18912303a60e7c24f896f12e22ecc3a685cd0bfe15f496f85510b0e2a0224fc7433042491c24f92bd19b5127e66b874d09464dfa103c201007205cc01f8e4125a6552c3f187d30fee1f644238209224e515c1cf830b0e9a173447c4173807e00e4190872f0402390496997f702e61f8c89194e90fa21f6c8c38881093e081c6348c6d035a1a6ca8d92b918e24fbc637449f8fc61f6c44087d1230e4fca103c20100721f8c3ed88810fa2461c72092d32fee0c8439791230e861cf4939840f25be491c9f6949b040e127c63b8953096a06b453b837d073e161a24fc6a10d36546c4a08c6518c618a49e9420797521a845d141739c824b4cbfb803f00720c8439782010e86448c0b9852b304224f449f8c4f096a29bc96f81390276279ca57855118961a74a738c5682e753a43f187d1230e4454190872f224631a40d68206807f00fc720800d0072080496987e30fb622040b981ad1956272ca4d8bd912d2546c689417382e6080401c832125a6) (q (ReplayFast.packedGroup 6 0x199413686550686003c0628459087e012c03d822300ca3f2c8408f33020647940b8825308021924205806f01ce3e8407a81df22e61e3440d880d20f6133402340f5813613b42448e5b174d011e088908102e2019483d8047210613cc07a81f1254209440768ef681eb3b6cc058ef6808f05c402340e78802025c9c881271fad01be205840102e2051c04c894d1cb64e447eb907b06be049c26692491f423d8484180478b1217d4037400f818a116485f843f01ea05341a1800f26a6195402388850f1a203407381c91dee0b1c8ba40e78caa562a023cf3b1e66133c3b781ea801f10fc85f845901ea05341a181ff028e0314111804b001e4d2c32a816d01ce43cc6a4816b04a6067c200840b22aa362436496cb0916083479d80471e65083607b81d902222214872825081cf10fc85f845901ea0534007934b0caa0d0c07b81d903fe051c062804b00ca08348b6816b033e45546ff8111110a1e3440680e704a3562c80d905f20f613340ea420d81f601fc393837303b73bbc0e48f2882db031422c804b1dea363c33582510e7e1ae4384862b0aa6108a007c43f217e116407a814d068603dc0ec80c50096019406782e1060e0c1417c916d05d237fc0b580e7001e044484490812042419c26a81d4829b03dc0ec805f04465d4c8a4826f22963fbc17083070caa0ba400790812042419c84a84cf0122137c17a400f81ee076402f85fb001e406c82f908501220efc2699163041903d60ec80c508b242fc1118f3920fe05b4088814d2ea64524137901f20660b84183809101ea457c26e9090829b42fc21f845920fe031479c825b0f1a203475d908700960194073c2231e2a0cc41ec807b04a6191c2058121172a1c3c737853b2b31031685f8e1b018a0094016811f029a039c0ed81972099076e08f83310446012c8b680cf05fe4d2a0a6c04b00f6088c032816b22da033c94b886b26961adc6c240e7818a046c07381db1c36116421f8223009605347d081c31dee03ec6df840b04a5053608781d9068605343c6880d01ee046c11184cf0f564d4c1e68e90818b019411196e703b6386c1a180e708b242fc21f804b069a45b40b58dc9012e03549a58655018a41fc84384d50f9d0316062808b012e012c8b6816b245e076c70d834301ce116407b8359208d031606a934b0caa025404b804b22da05ac0ed8e1b0686039c22c843f018a1e943e7c42f1012438c0f591731f511e9677b81c31f410d660ec84cf001e1f3c0898fa885d30ba4817434d8096088c032835883b7012c111806503b60d34040811906b303246e4434d9e9e49747aa42ff9e26094a0edce1b03b60bfc7ab91551ea90bfe025807b00ca0bfa0edce1b009601ec03281db05ff020408c835901922d420edc0e7077e0b9c0ed80f51c36116485f804b00f6088c0328f5d1eb6133c0318f5505fe4a5c917934b069a1884064968516a10bfe02580cf05fe45b40408f4d02d626dc04887a49c37116411180651fde42b484f91ea85d340cc007903481cf460c07381971f81039e22c91831f9642fc7e784cf009601ec111806521e65d448b692011f660d0c06480cf01ce3b549a5808d1b92043c19881190236047c7a58f6f0fe2077c7ea82e90ead37269c882529b1f363c6e44dff9e563cec79c8f331e460b9c0074dc9809647ba6c7cef508b24e4a6c4c22300960194c04839b2b9e0e44129802d0c4a0cb435b938f1359361632d8621277d356e08f8f969a73184c0f8860a897b12f494c4d139ac613b49604cf980a2094a110c22105d60a3a617c6ad0c620a5c3484c0787360a649024c058b7604dca884c0383720e625d3c069006209c429d8f12972b13b4b4f93bd0a761fc24a6c4ed1299048604d975326a640a49e793af091e04840da853b02512c4604c905a95df07d41c698389503185c120863e942318bc318917893cb4da4b9a81610c5e4edc348838b307d276647e871e93971c5492649c3a27a226a4dbcf5f0bf63d724dad3db219d26c62b9856f16b117de2fb8fcf0bea424a4d6cd39010917de2fb90929353414ca54900092df1d2cb8c874c92d3533c19e495995a62b642b78ad0929f171c28986eb098a03fc1fd4947ab1e074a4a1c6b727324df49c84921a77616dc96644bf9dc23a64c1e855287f713141fd84be91f323e467586a5171d23e635186a116d51f06b268b8f0d3e34ca300c241289e395a2fec7412bea0b2c375458d846e465a251c4ed27790dde30b9778868f17643a6430d8b9a42e20d4c3b917bd061ea57870925b905ce19891ec807742e423895468073390401c92d30e4e061c0b9839b00763104abe87430e7a1d040d48d03061a04ac2c6430d9a2e06b44fa89210fc62fa43ec87a11cf2080c4a78ab28353345c0d6853d026e5c8c3e887d9222a461c3d088f88077390401c92d30e4e55f40c38173073608241a381370f82023c2fe8d2113b230e439781a909462c7c3eb87d90fb61f4c42e88470e6e1fdca2b83c3061a0c4c1cf83770e961d3495e86bb0b9a348ca0886010c3a1a74342856d007517f61a385250f8206b43968137030e0824720803925a61c9cabe839b0e861d044a187d90fb61e84413873703a63dac2a4809d0ada0fac2528c170bfa308a4a1c18707361f040d680390e4e2b9c1a381370a7a082472092d32afa05cc7df833d06822e7c18e82370482) (ReplayFast.packedGroup 6 0x3f9200fc12f22cd00562df9302801b17049764003803e49c406e93dd003e032c1b38003119a230c462951b0e2e185c43a93d9116e1cbc19087010a464fc2001c6490342032c00f8367000601a403393f10e1a0d941cf80dd140609041b184fd001a019437994190fa9000e27e8021002a032c06e825300060d8c06d806b00d2019ca8d871710ee220441987fd0b3a15a4bca93f10a6605242e689b30a461c344e683650e5a16b42c5839f234a11acaec87610d32236c185874727b200fc16b868f054d167627e871700c913f606e93dd003e032c1b389f7141e13f443b87d31cae4f6449640658196192400f93d906ce01ac032861704821674540863d07d61a842308511133e369448d459d90ae214c3ed887d1cae546c49b44fd80d6019c39285692f2a177433389b881bb4f74324801f01960d9c2fe80dd119a231445f87170b3a08dc6f38fed117a232c2dc872b0d3a13f4959459d803e032c1b388cd27ba231438b86490bfa22fc03580652cd200342b793d90e3e23f445b40dd819601a4033866f0cca0d941cf80dd06c6007c06583670c9217f44e2806900ca379c7f68117133e285418585b90b39037600a8021049a037438493f081bb1adc0348067019619bc3328365003e0d9c324871301ba01ac387864b0a46102c4cf85690a663f6c2e689db0e8e1a3c85c8a148cdf032c03480670cde0e7c33283648d931a748d2466f8c9217f40348065002a0084337830b022e093435b806b00d2019c03286e51d1e1af63a385688cdf0d8c9ee864907821fe443c951b137213f439246678ade0032332c70d27e1192600f80cb06ce000c4c288bb0c92000c1208979047a235435b823706c601a403380651ce65e7432d870b12fe0d9438b95928c93007c0658367130a000c45d864912fe546c43b87d3232e4f6448a4649800601ac034866f27a218a44bc89832ff6531a315c72d2e3d17f60358065270517d61f5956e8b2f1ae416f45398d3e39ea0d0c5190341134eb08942e83471a8479741a180d6019423340cba3ea007e065801f03424fb445341a180ca019c26981a300d6019c032856922c2119a06cc3a10785007e0338065003e04ac0d0853d274d007e86480cb0a7a019c06c801f1161036699489730bba0032065c06700ca0a3406c80cb2439134e033806b27d614e4033801f09a601acbca44d380ce019426981a3051a228a269c0d90196134c10c86630a73019c03288a327c605da269c00311de019c03281a1025643244c2842f8e32509a1b1c36312aa10bc00a802127a2094a217c42f00d20194c2288b886c710bc1b184d289fb01ac032856f08ce146400644d380d601a44d44363885e01ac034806709a623ac1b18fe10e8e15aa26fc5c50c15134e2178069271622e2217c8b9085e003449e872712ba4f744aa806900ca546c1b5887727b21f4c48887e3232e04ac11b895125ce25142b796ec885f24f4032851926e5108e2e2919a879b14b48504359a6a640621a6d4cf067a1be437f946e85ff216cb1342f58e2656d4a3342e98c4e088c326426d87765b6212dd65d0e961b8c3728749076e4782128c3b3257908369cd81eba5fe568a0eac097283901ee4d896a280df3f4c2fd908e808f108420e86b50cb5003e032804b044601ec0078085135a0324067934b008e199c03783d728c9011e032804b044601ec00789ad010a0324067934b008e1994863810704a601bc0f58649049a44dc1069277065a0752106c0650096088c03d800f135a021406480cf2696011c332825300de1014a3241eb880e5bd20eac5fd2de1011e025800f008e02120cfc08d01263b220b6c08f22f9056638781518b2e13acb5d414d87360e420a3c4cd092e13f48d780a0824f1acc16c41218b8a1562081d09b0aad017eb0c9464801f003c111805f020601bc111804b00ca3fbc138815904a603544f397568207003c111810308b604460a497568207003c111845f1da61ba4037935081eb45e42aa40c58e1e14ec06240e7a3d614d4a4640c58a7200c2037c04b04a61884bab405f809645b4067934b001e088c02f86652ead017e02f804b22da011e06780472695017e025916d019e4d2c00782230cce5d5a023c2231dea094a007c04b0446094c02380c5001e017c04b809500de3c147a281c51d7901be02580c922da0c1c0b0902680bf011c18390270446012c03d806527225a7c3329690808f012c03d822300ca011c0b6827101aa094c3239692808f088c7f784590096094c323866a801f031422c90bf087e088c00780472ea64524137975122963fbc183816b00be3f2c8f2904680bf195402f80f5099e039c217880702063c84791806f1e55040ebee8fc323ca40ea07acf3920ca4244bee84dd0edd011e0628459217e10fc025807b044601941a180471e72423483f81712876094c3c684010c92102c4068ebb210e026c78a8e5b02422e5477a8e6f20de09c2023c34308b210fc111804b00ca011c402935304e25adcb4f80d5019e038c8b6816b04a610042058e6f2722122c08780f5210a40bc80d905f09a603e40f281d481eb0544267805f0f1a1e1c4068ebb203a40c4831806f81f21af2023c43f0caa011c03780e78f1a2034ac5406f82da19941a1800f018a012c03d822300ca2254037933702d6094ca1d80e71e1901be78b8fd1022205c40a8404782da))) (q (ReplayFast.packedGroup 6 0x1e3454583e32cc224523c6c3e30f1914ee351853a922b29f4a658a868f1b23ac3c6883911a91e362dd826b10da1e84413878d0e6604c41018549039a148c29281a72e9632ca3c6c5bb04d615dc95986f10f1923ae001804512fa33044758a851223177493391c3076e231c28f8d1e91d715dc10185dd24ce4e741cf88ea91fb09ac43687a103a60274413973f25ea27e47b585cd07d6148c9ce84c11766120423c847d105d236e10183c6919b0fe453e47ed88e24eaa29dc24318090c9e2d685b91925011602283270e221fb42e185330bce46e43a693a10a7653ac2d347ed90ca011229dc1f5036e14ec94047e98bb25d2cb3c85a2864f011419383f18b862192193c327008a23346518c910d4232a41358c4d0b7a1bdc65082090fda0fc43f448cd808a16ec46d91e3119a179c9d0826b11aa1d7c43c88fd0e66550c66348fd84d623f470787e891fb44e464c81a3196d23be351983691d750bc5db48dba5b2011246ac6a10d36326a466d1b90089220e101812f27fd21c693f85a290375e8457d47e9868a3824ae943278e4e0c9c02244fd90ee1f4c47f4327982e302c37b84fc834716e41fc81a30dde1bc478389aa808b011464f8c0b194606b41908af7048241a443894db194d0116193826b1036552c46a80450fd232b46278cab15f2082419082410faa3e941cf869b257a32c23f4c7e918a2220cb068a6e8fd31fa410493b48fd31264b068a82808b0114358881b2a96235446687e9189e32ac8e78bb28fd3149446d8c5318aa2e8462881370642185c38d81ad0fd20df4b08910e91b706b446d929b0fce442447f48db835a2ed4104922a91ab30445fb8c0f041204dc56e82410682531c3e98c150fee232a466c0032e4a605489f48cba9b60f0a462c0031f46144c35885e311be1b9c3608e35118d22c68098cb6864f011435883271816328c65488b1118a2d5206ec5b1110e461c0d693a1227e17341cf8f0101b923164b68321048637949b048b1864e328c45888b98d36228c65348b1800601141938c0b189a0f8c01c97cf1952328464f81ad0b6225b4358826b0e6e20743d1919d22562ec404e826d11be0b7c11b8fa48fdb09ac3af937110f2173489c93a1194917f6a098cb4864f206c2fe91e3064e32cc7f18caa864f22e4193869b114622c2193c5ad11460c9c65d866d0fd922e62d688b9101b1a6c451880c918700e498148bfafca3d9a45ec0031d8a1b04358870300464af43a489f1229a1b9c0fe8301238d22ee153977d06021d2a45cc26b24f122c6a448668864f5f3c1a2852504d6522430c875f1d620c9c2e695d327425a3a442c3fb110a02aa453c5c70a261ac4a4f861308ee03f49dc83fb110b007486c48638d461a6c5af48398d82470a40dc3e3008920369898cc68f9f144c35892be8bfb305c2fe80448f1b15dc5ee45fd89fa0f8e28985c707c5173e35597808933080c9da43f1874253da1bcd7a115ed0cae2e68eb0800b1c5c19091850c72001214fc0032e364aa4a51415186020a7c0a885ce808b1c9c0224329a4b217f44f84045893232446498525192e302413580452742173434b8c9b0d363ac2022cc9d0a4a16b464b896512c609ac64c86170e2e1f3c64d869b298e550c436888726ee1e341bc804507e220e43f9832b06521aec00985910cba203475d47cf92ce1e9636086a710350c9e193871910c512661358499195a327c65995bd0d4216e43af88790f4a550c65847a58d82470c655856f22721a5c65744998f4a16bc44286a111461264653896d195211c430c868305122d5445386b326c1126645886a10f9e4e842e685af04d6331c24c9661197122de35d93aa91630fe435085af11624834a76820c916309acbed8cc2841b11c410648a784d6468a451c0030d4e1b0437185f91d8a1d2492592bc910b16bc3d2826b194633042928885197e1a7423895b9217217349d08cbd0e2e187491492f8910b1a9c360897d103717e4402c6e30f57000cbc747a59822305c6068c0b07f216e435087a5182a11c49aa87ab27551e966068c0b0d821e949aa43798c3209ac3c690b50d760de46d047cf87f216e4aa147ab8d761e968e18e548d2f48ccb9890c50d2d0546b5d815124bd1e361358db1238632523c3d07920e216247cc476f8e161d1c348474f80065d340da92cf09021a9c1c78df10d26492428b80a505a119be14c95771ac5192620c93b10aad0f6e1ed859e84d71c9c13586490e561d3c663866f2e2a1bde2df86f68cdf1d3c395826b194e04dc337474fa3721922399cca92cbe33021c1d13f07063d92380c24315090f661ec870e84d709ac979864887b3000c8da426b8c920f64135466f8e661cac3989429198d0f6600185c10bce536444d89010a5a1c542a88f9f00ae0f6433746f7800617647c6930d0ccd19beace93008cdb04dc65446678bb21d22332d37f0e9d1926001872d0e5632c4353864912e2096c13546498e5a1cac3608cb08bfb18bcb9a45f98d4e37d22cec5d90c19162e356874486c7179c2b2426b8e5e09ac3938c1684d709ac397836309fb3f8c60743638e5a1cbc60685bf0e6654a452e8e09288d09ae396872f181a302c12ec5c110c90686368874881bb16c4b0a40db8e5a42da065c4032b0101ae135866c80d304ac8b340678dda1bdc12e406590a218aa01fc6b1139500867d58fe70bf2) (q (ReplayFast.packedGroup 6 0x4592081c0450e2a09ac359958d07365e444e585a9195a325ca7b8887073e216489f92bd0e9632f465f86bb1ed90016022800518a60b3c06ed7a115d10016022832b01ba1a640028103123223ba081c6a10d32040c47586a111aa1b0412e8c950412324c3a581ad0cd9040e4758c08800b0cac06e86a10d36040c0228e1b1b920ad429880050e0114c67d185308e031a8446a8697193100161908717000a459c291973c856b30543e78c0881bb0cac02282b501ba1c541ce8bf704d6207443b951b118a3e941218b590e022d7206ec2b50656011438a826b073a37246d18d89103a21dca8d8df91f4a090c5ab80dd16b90ad61958045056a206a490c3eb02564b9240dc81b0d66248401c9790924309ac40e88772a362314bd08afd04d6037457c48c584d6303c6098701a6f653da15ac0450656040c6e482b51c4a3624298cc0b05ab178446242b584d6207443b87370fb6546c6fc82b502561f8a15ac0451b92171438a826b1ed21564291870d0a625c6c15a839f240642ec0ff830b0c1a184c46285e30a3e41cc552821f12ba0b52195c103008a0cac34c870116b61a9464b8919873a272a380c699182201141bc8cb5041200e43809791025624ac6564701808a4bcca058cad192e06b434e892529b632fa195cc11064201141358379196a16dca7b9123073e0e84095913f0e962edc97292232f29040e0818045150a29741958a390d661c043508a7d11d700e44e54701af42288a195c8a5150a1a8c380919727f21f445439187227e404c1cf86a7247e0a2454442b584d644fc3a68c13065632ba081c04504d60de448c82b51982316465d82030b6e04bc0818b6102621a8cacd8946820704bc2db826b0d660e6cbc889cb193a245446a8d971242040c89142b592320de40228715056a16a42db958d101a32d215ac91906f2011415a8c5318a208142be88eb059f1a8c49f803916850ad648c8379008a1c5410182b51c5232dcac6869b0d4217042e4891519350ad6101816b196a378c16788eb025e082c4e9879b0fa60e7c9dd81d3067a069c15a831d1be12fde2d4911f1aa924fe34c86a11396312a475c26b2e7e4acc2e687170e3223aa48cc37904d624646608c591976305c2db812f0642220c891839f0d361d2c3608cc692330de402289190b6e16c46aa8cab0d6249144e5491986f2011448c8e31127e2fdc628812f0afa238ca1487170d323152718c2031c621acc01c8cb713965e443508c9518120b04649491982d60de46298cb51bc6304409789190fc538c61018e29996e1a8c4318b59257a0e7c9294cb784d620749018877073e546c89f874d196e173496842cfa3760b3c38b85cd274232f262ad01318a919fe144867e9c4b2404c1589709c3720e4431415182a20ca26ffd1950ac537d642688590cfd37c69e48b5a9bdf3fd42ec931a974314ac5d04d459a8a1d226f1ccc1297232d26e4c5c50a5a4bccba585d92505363ebc18e929b1316c42de8c929b0b56ec3a5481b8b6e206a6bcc5b7176935562de85b719290b5628182d49a93305c62c83a11779328e2f780e4917322e46518497092a3b9a651d03f09423ba245cceeb2092126c82046d98bde1b62446d68b083d173e24085ce901b5e645ac466d873e2492334d0db28bd0de633180448263090c5b040458e4e01146518ca906f2011445c8ca2808b1c9c098804518a23f8c62c45fd8a665f5a03dc6bb2c4d01163938131008a09ac40685fd111a32ec336853b00f6352445186689a932484bd194f70207069c18e946c8007000c0814b1180062c420eac00303a9031600180c484b7000c12d4d4580064c3202fc00300bd03d600180f481cf000c0734a118006284217ac00305e920c600188308517000c14547f580061fd24b7c00312dd347e00191789287000c4a141578006055a652c003271d31360018e9c9817000c7414bdd800638924e8c00313a12ee60018dee974f000c7294ba18006595a5cac0031bc52d460018d788d8b000c3624add80063512281c0030a052a0600196e6942b000c6aa4a0f80065ff2501c0031fad27e600197f493cf000c4f349f78006519a4edc0032e4d273600197a8938b000cba049b980065dfa4dbc0032b9d26ce0019192918f000c46349ad80065c624d5c0031e29141600185049353000cb36499f800640a24cbc0032b91261600195cc9307000c8ed497f800652ca4bcc00327212596001939692c7000c8ef495d80064c7a4adc0032659255600191fa91bf000c46f495180064a824a6c003239525160019248927b000c92549378006478247ec00321a9039600180e48063000c01848bf8006426a446c5fd0ade16ecbf2888d0d36228ca44488d84d651da406c131008a22fc6608cbb0b6624dc336880d041216cc135875f111a248488484f5034e3efc47e4937998209ac64e87330d4219b497a48bf826216ec7f188be922b1b0448a48b184d6547c458491b976a599c65b48eba7424e745dc478d8d66404a098c727008a1e346298c590262000c28986b12f9e177493391c32cba39441db86c1254244f48684131927e04c44888a6e8263312c1fc891b0b7615dc098854b104a214cb30941b18a91e36022878d11d6261c488c003122123ae02288eb07c609ac2dd891b125b20743af88772212256a48dc8d511de1b044cb891585320ca43a4478d91d6) (ReplayFast.packedGroup 6 0x14ac931454d8e1e0f742a69720a03316dc6804bcd8b7616c45e6500997a216cc5f148ad8af215fc456495b876e0ed44ad4ff5a68a1d327f3c5b70b7a338a7f2c4370a5638749724fe1881a50aa7eec5c51e552f7e1da8bde9fb74e24b0196089faf0b349874e9d8b7a3a72797cf2f0ade15f45264fd58b6233227e9c5bb2a793f3e2dd94fa9f8716dc5f14fb3863e3b6a7d6cbe32a062f427d0cd071fc6349a7ccc43726fa1884b0293889f2316f45494f5d8a563d727c7c40d2a0d3e360fc874c9eef17c43a44f6f8e321c5c5f54f6da9c2349a7b1c1b30b4a168c3868ffc8b4b06cc2d24f61a27a168a7aecf4f1a9b03949358d4c9eb73d140dc4f57a8864fd27a7d6d9118e1d2a7a6c6af0a22379c2058e27239a45743128dd4976316ec5d84f4ba64e57527a2c3b72db13cbe5288577179d314644c840d25ce189c435950697a72f942b78bd285e70bcc6284f2b886e14ac70e92de9e4716dc2de8bc29e2b16eca7e4f078b762932782c5bb0b6e2f3a781c5bd0b6e2c12780cf01166a1a6c59b4f018d3e1a8c5f64ef7ac862dc434f8d069dd716ec2de8bbe9dd316f46304e518b6e16ec67e4e358b7616dc58744098a2210248d393051c6932d618f813707f225a2058c0b1196924ae48d86cf0a62144c888831b1ca25c5c49549b393661baa773c5d509293b860ad8cc29db716ec09b83489d9341cc16f45398a4a14e2761c0fd05b52d4e7618b530d3a2d7a761c69f0d4a326a760c52b2c713af635c89ca9d77177c24a4ba18e2a2e8275ccd1f25bd17a629585c10b3e169452e85e930713ac694f81b89d3b16c466b4e998e261ad48534e91827e3ada6e4cdc905ad3a3e07281b32ad52a762bf857315393a0e1d98c0296a3394c2e28cb716a105f60be83649cf7142c97d4e7381fe36fa718d3531c6139764f396189be31abc713840b0c4a37c272dce410d0e5aca72cc5372e15394e1dc965a9413101c5044e418bce4a2a40dd28509d2206a287c40b0a1e3eb48548e35a1de117a652c6b7194938ce323805e9c6309c417c82d69413188420c8a089c5b1714279860a8557046408d82aa9c535c2c09e45298a5614a2712d37d0ca63fb4a554e218e26188cb484d7fa6a635fa150c2a105ee4cba70dc2712d3e56226fcd5e90ade57ba6f8c4c11baa474cab04de3ac1644f26e4d4ff05b5365e4cf921499f310149fa4ced8c4e347a661c6251369330617c976c997f145c28380e4997b03447ee4cb78776178c3a64cb5a71a5c042344cad8d761d2a650c6a10d3633b264cd1072d21325ea089611224d315627286e298a32ab42b78a9c98230cb46084c138b7e1d12608cec32bd52fde46f86ea976316f46664b5d8d621b925adc7090b3d2d0e29985e92d0d2bf6944980695f31a9c35f86e295d30eec1dc850a94bb1c54296870e944706b4adc4a15acd600c2504c715117e280a285c50b0a3a03924bfc1052c0125f61dc80e492f71d0437243af875e0ec4072497780720b724bac7390dd5253eb35897e929b1ac44a749478b9224642a985510806347a48cc5c90a5e22fc68f84150ab1235648c88d5197d24fe16b8cf905b519ae384855b0cd524ae358853101fe11da48dc6b12a41246646a869d192d23be0b2813c91db1cfc80948eb96ce20723bccf410a3e1de4bbb46658d62144c332949e864f15cc19348c58e7e1b923e7c52d0f9d22de0fe80e49163084450a48638bba351240dc5d52a4520363528e2c8fdb16c49c347cf8e2a38ca380c5b50b66333236ac4372f291b4e3ee95dc8cdb16b429296410fc519965ee83788a631ac48ea44958b8a388223ac5bb0b6e32821c1c5c50c190de628985c70c250cae96d8e22862304dc8b342cf976215dc52442b58b7616c464f42ad8da61b5407241fb865a07ec0fb82ab8efa0d920a8c6c10d4e054495e40058e4e00120d5c301065104c611f93f8820725345ee40dd863e3792002c0051982037402281ab0d460e6c5b0404581ba00146608c59008a09ac3318cbb0b6e082439b88010fb6214c0818b61026254545de83b3273a1d2c95e85cd0d76331c89493ab11da46cc27a846b050a0fac24a95a9253a3272081cc590cc609ac65d85b70d660e6cbc889cb1966327448a94f7198e0e7c23888b70e9503760028cc1008a0de406e86990d461a845b088eb1939037660b826b197616dc39b87db1cae2c02002c045000a040c62980dd127e1a8c1cd8b4281bb040c06e8c528207001408186990e6a06ac1cd82ad0d4623bc43186c105562d6415a838316b90ad610486c10e2e546c8d4887f11020c2c42387fd0dce449c27a839f0cc90ab6002810303560e6c34c897d16b61a7c65f86c104b50aae2898a0883571a6402289cb2f2206ac477891511a906ae02286992f22272c64b86a50d3a2d6c48a8cbe820700141bc8103008a06ac15597a1055a16dc57d42adaf4209ac15694f7073e44fc57e42ad84d62d6497b891a855709ac38b880d050f16dc8d241ab8e2a09ac359958d07365e444e585a90e6e20743fe88772a3606ac893839f227e32bc64c874b257a1aec3f68cc2835725d4458891a82070de4002826b12ee25ec65a810316b616dc10494f7110e1cdcad2839f05ce21643d187db062244fc95e874b26da32f465f86bb0e9a18744dd867d0b9a179c1568287055644a4656912b128e133423a81ab026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8443b87d3152214ac3308e0f0d3a1a6401c801f0e3a15e44a089892fda3efc8d4820906d62bd411b812b06163ebc9728e9b05bd2626ab992e692831cac38c872110ee1f4c29586611c1e1a7434d86990e2a22043fe803911aa26548d497ed1f7e449c76b830b046e04ac1cf83a105ae4b9489f8c1f07fe0a5431989f686db2a4438c89892aba2a443958719003e0db44a086c918bd25063958579234a1a74630894118961c064a1813925cd0db6aae872b0e320db22a0c7190e4221dc3e9872b0e02538470783cf1f7e150467e47018e5615bcaa78e0f079e1c024c4c72b0e42295443b856f2d36295a03dc61d00f519862d4955487a70c7c3ee872b13122c0c6678a5126da08e430e952b0cc20f4c91c4a918e3a5a5a547c5252a5529e6979956f120204e409d840726fa00c252bc81d1b6216e462f4a558e5631ac62d869d0b6a46924c6c901131928ee7d18a3a94a7389c2888de70c4e45dc6f84a51999e097c5814a4fa82247149dd4a4d87365b6c1678d1e94970e8494d81c12fa1246676e97b3123252ba524c8ff168928ee16a8c0a915b23fc636489f87360b3a3e1c4130019143e3958cc286db1a6c8d242cf86660a541cb81991aa1007e83c82cf003e295c2bf85770afa2eec5ea8be7248e1714a158fdd179260841f58bf128d62fb200fc2cf20f2007c53c836d154259d42b78ab10bba499c1cf97d103fe1f0a1b6c719059e007c39088770fa641e484f8a790e321c8444087fd10ee213c43c88af1ea62ac4be883c70af20e7c1858a89248e0db455a8edf1e9d0db654a86a1152a40a43158dcd0bea2aa2167d07906da0b3c4568f2f1476294c783889f149a15cc5248f2f0d3a143c525489f913e1cac8d288010dde21748e188630dee1aec2e38a4f0cfa11c45254a3b859e0db483c88ad149a3cbc44f8f072a860fe43328a4a915b0db4167872b20f228ec6b88a4b0d3a16f48d2871714aa198c4568a49081a3f9251dc36d059e41e45298a3b0e2e295433188ad14a229242db8fe514e70facaa14a3b8d361cac85591a507d616c475d42cf86da41e42bf857714762e9479782cf040629cc34d869d17a22efc287d1fd0a1d29ce47d872b14e629d62d4886294e74d949014a3ba0f215f42bf836d1476198c6b8872b176a3c8c5e1840d0d3a3f948d2871717c928ee83c857d0afe0db4331872b17c62ed451d869b0b52550c8d283eb0e2e3f945f24a3da5e655bc09583eb286128ee5f18bb50d363cac939966317c90db6395871906da28ec00f8a730e4221dc51e869f234a16ec2d487e5288a1a7c3958a611eb24dac6f78a9a947b1c6439088770fa623fc51e4a73803e28ec53985bb06da28dc34f87190e56469251dc36d0e321cac53a8a910e4221dc6b88a3b1c1e3bfc5474a3b8d3e1a7451d4a9194ea0db438c872110ee1f4c548957328152a4638c872b16ce383c39088771f2242ac1f5956f151f5ffc2d88a8e94eb0db438c872b20f215fc2be8a7515221714a158d7130422d4c7118d8923492a4638c872110ee1cac6b895e915225ffc64a4a91b04216a47074a758cc6426c83c496b8b6e16ec54d486f94e615bc53a436d803e0db4856896b0e321c8444087fd10ee1f943e997ed1f7e08dc1e793a90e261adcbff88ff151a171c01c94f12b1a29821e7c7190e4221dc3e98fbf2fda010c43a87dd063e0d2c42f872b0d36186495290ab04765dd4707886f26da16c41e7496b8e3229cc47bc31f062122ae455916686db007c38e836d0e3241e410a872110ee1f4c47b8a9111fe25ac54d4a9191fe29ca47bc7190e4221dc10a871d06da1cac47b90950e7e1d0c2d485c91c1e1a7454897ed041246a451282371f5d42d634d869d152523de3e98a751f7e5ffc2bc812b11ee35ac53850ad8e321c8443b87d3213f55cc970401f8e32007a84dc57d0e5642542d485c929c2383a00fc31f003d425638c872110ee1f4cab992dea1230fac420508f9a0e2c54842c2412a252b4e0978ad30681420e56a979915792b4e13f8184822b1cac9998fc3022a41a456941158c321a6c1208114a10308145a4507f8e32544c3b082792bb941ee86c913c9f5f3eac185827905ae5d4c7d750798e3a0dc4827430584ea5d24182874aa0e31acc067831923560b5a837c8df05ad41a62db933296d32e1caf08b6898d3316c2388c6899473e7c9808e408f4f17c465142478f4e091a832c69f0d3a2cba75dd56f149d330e34f936a96f35304a028c7e8763188466141fb876207ea0d1c56f03450b562ec82d493071bb45bc4007817a001a316ccf9130514a62948eba80d718b4035466f873619ba2efc5df3081418ec0e89da99f3189467c419f811e067a82fc52f2239416e2dd94e293771cac4dd49d18e2a27426dccdb90d2137163978dc48f6701843d943c58b6e0f126d6c6a31b5935b62de8d6c9b6316cc6d84a0f812a283a28ac0df0a293b8e17c8ee29b431cac6d04b798e622de26bbc7191aed37ae2e18dea800f02ec00350498b7a60ba41bc5af106d27e6c1389f8a0831ab4bf744e38216138a81fd5cb29b93e963978fa4a06726c4b514b8d8d362e32818c6a32c793dc62dc8f70936f16dcab8461bab9626da1f6c3ed0c3618ea4d8d6a5136215e45b7502f8d66397a0fcd2670bba4d0c0fc973280cf4ccc03395e4a05316f454a501f87ee0fd4546501b886e) (ReplayFast.packedGroup 6 0x2dd473a83cf16a615e45b4442980ea010c38c8721063e459c09588770fa6383c21495a708aa23fc58a44558e3201d439088770fa6010c18f91670256383c21495a70e5a2c7418f87192abe459a214cb872c663f8c9798b7486c72d3c6418fe30b6e31c473a8c652dba18ac04f8c7b0b82003497183eb095a315a036c7190e4221dc3e9804300ea0c7c8b3812b00da0d8c47f92e11a0d0d8e18f871922ce04ac39088770fa65e6447f82ffa5c22dd2036c07500860c7c38c916702561c8443b87d300da0bfc47f940b1a0d0bfebcc8b871fc6502c5ba406d80ea010c0368b6705fd01b603a806d19110b8e390887710f2213c6e6406d80ea010cbcc8b4e808701b415480750e32007c18f84290c6a1c4c48c836322ce11542e380432b1a47da021c7190e4222043fe88750fba21dc3f287d32fda0c7c8b38043074242641e0907f05c5115638c807506c61c8444087fd10ee1e6cbf68237063e459c00f806d0852246435c81371a02449c8d4839f07420c2c616839b05be0274054912b034e4f244c2870b080a35a21b1c01f00ea01b42148919063e1c641b1442980ea0c7c03687190e42459c43b87d30eee04dc84741c7a536071c76543d58256502a1b1c31118e108e62df859c81a714cc1b1406d8e3201b439088750fba21dc3e9807501a608e447f8b1526ca41fa11cd0ad01a701b403a97ed046e1c6439088770fa61c74069823911fe34048d496ef2bea0c2c1b58b1504e65dea11cc0d30e321c8443b87d300ea3efc095803925ca08e422a8ce28473034c00f80752fda08dc38c872110ee1f4c7df812b0d6e0f3c97283eb14f200e4021831f10ea1f740b5936d08aa27b465c8d152bea2c94695823904be48e430f84290a4e11bc1ea44558e3201b439088770d6e5fb411b87d31f7e04ac00f871d23520c2c16f8ec71d365a621e7c40d0ca21c242aa40d380ea1c64036872110ee1f4c00f803905fe262422a86a1079e034a22ac0750e321c8443b87d319d2421458443cf8e321c8443b87d31f7e04ac97287e500725fb411b88810ffa1a64a78887f108e1a846938c43224e46a41cf830b1e9e0b7c16b8ec71d36028c14a8c97033a40fc2bc83ff11a90bfe38c872110ee1f4c7df812b11021ff417f8fcf1c1e23fc68095e5224e0db62f395c685ff1c6439088770fa6213c43c852b25e64b9433083eb1c1e3734b1740d391fe341a036c06d00ea1c6418f9167025604dc9708c7080db01d4641871d01a6319438c801f0e420c7c7f1916710fa21fc638812b101e211c97392e518ae0fac2bc95e109f211540ff836b00da069206cc6fb0a91034e03a8c65191201d435085bd0e320c7c8b391a5025604dcae192f318e102be73a84132f66092c001407b8b8e1ae401c90a724ce034c43140758e320bfc39088810ffa0db400f83cf1ae201d403d892b11d6036438c872110ea1f7483184d3167e2e140578ac681b32dbc59d820901b123ae38c872110ee1f94395869f288a5d7c707407b803e0db417f83cf00ea23dc03d44d38e321c8443f884709a501ee01c8d710e321c8443a87dd10fa216c74c906300f65f4410496c12bb901ee1cf83a10e9630ac03d8ae080eb0f3c1b682ff11d623dc6b8892b0e32294c39088810ffa21fc423872b00ea469434f89b1192e2dba03ac5a92a9639042f3807491d70db427e86d2915b44f42998e6c8da700e435886d3110b026404a82dc8da700e435897cf1e8a597446f97e301c90f3e1b686d312561c6439088770fa61cac3bb83cf234a23fc77b46d3803e2504369836d05fe1ac444244d38ade08242699410910b00e438c872111021ff443b87e50e561c743bb83cf234a1a6c8db84fd29e11b4e1b6803913121ac4be78f452cba237c07280a705be13f611b97ec879f0f3c728432ba48e0caca1542ff86da0bfc27e8d7114a624ac38e8ff91efa1cac38c871f10ee1f4c524869f266513f617f836d0d62007c27e85c706f2144c8fe949f0422221423b44fd8eee22b217fc36d0d620bfc1bc8fa30a262f74a4f42ff91d6007c1b68d710e3a1c6483197cf0da60bfc27e871f1e9a3fe217fc71918de2bb4390861d05fd1b4e35d874b073e1b4c47bc71911ed1b4e38c8c6f15da1c8412f86d310e923ae00f894111d622b67be872b0e321c848d288770d361f4c45648eb86da1dde2e4909486db1ddc00f836d11d61cac2ee9267073e5f440ff93670c2216a428c8e0f03f21a7c34e88d68eef23ac00f836d0e321c8444087fd00721774933839f07825f4418581ff269e1ddc3084941807226244a081f893131acc9ac47778a3207e6b8d966124ce1774488915b243607e40aa8776928314642ef86b30072470c2ee92672e36374c36786110a36257448889511e150bfe17f887c91d723ac78a872b0e32469434e88f718b523ae856836c8a8300e472f436d8e562a441b685411bf2540470745418e321c8443b87d30a5615042bc95e90cc2383a2a0c52b0e321c8443b87d30cc223ac7078b532fda08dc7c743d391be1b9a1b6ca910e561c6400f816b0e4221dc43e88750fa6216c1b695010a82383c34e97ed1f7e08dc02195f511fe0f4a1b6c7190e4221d43ee88770fa61cac00f816b0a561984707869b0d3a0db466f8991063e5fb47df936d14f208dc0218cd5160a57d411c8ce10c3a54ac12f852724710db6395836d0e32)) (q (ReplayFast.packedGroup 6 0x6ba479c6d1034237643a548f18bce034c7c68dd291d71cbc3968dbd14c6081461841518d8246e40a848dd8d8205460a8874891af1afc31495fa919b1a843518b6490e35da4724486f8b6e2aca422ccc7193a11c4659482f872207d41cb480fa602488c34747ef8b9248423f4ca7f119a2a1230fc51f0dd5110e3f484430c3d1fa682a8e890896415a221c45108863a2a333ce610cce3eda3bfd7c7267a5f223bdc77b0d421a8c5b1462bafce0b5a2d3c5a70c5634223bdcb710d4a33323bbc5bb0b6233ea380ced111ba235a315c3f307ee33aa2d3c3f507ee334a2d0c8e7051224ea241d05f0b8218ac6ef848321a50eb62d085a70e7e0eb4a48882e8daf08141018c848d6b2acc1048a7a8ccf11147dc46618b6216dc66a462b805a17042438dde8c3f3a34222905c8c071b5cb23447f88fe49822f2c4850bc9177e1f085668bb3026c04a88b912cd17468779263005a51722ced4ad005a123a293c6252785134e04f8e7689630bfc596432790d248d422640b7864e5c4203bc077016e3cb2227c6292429113622784b108a2113475244b19d2e114c83a44ad805a108223bc5510e7e1942237c46f146615e4515446f8afe15ec593444fa0ee42342278ea688ab1234b0d926e88831abc313865088530e14002440b80b2107a1e7c05708410eb625894d4868f0afcafe41eb83d61e02193d22d1d3d0b3e7d882cf28123a02189ce85209a112482342ff961611c458f42cfa07a110473e42b5a69233c2130d6b706c1079e0b081e683f3206c19341e99eb215fc15a40ab93ce365a001ce751dba104c2e486b52dc652dc02880032f6602ac0688101092243fa093d7ff1fa904562de8b6280db171c1bc851300da03e669c85d080f7206c9828e23285501d665b85bf00ea1764333887109da122c3f4802d036d01d61d9834680db144c23b949e80874c545d38a02807721bc2be857718d5007e036801f0926010c01d8be717563f8c5ea85c900ea15e49238bba80eb3f8c5ea82090b6e241c4858725275a21fc44088470ffa180ca0883c709a203e40f482e70ef61dccac88260803f01d401d804317922f9c2db801f1fc62f5403d8b370d4a3bfcae091a50e2e418c5f8407b8076010c00f8bab17ce2f2403a8fe317aa0824486807b0e022eea03dc5792bc2211484e40758076010c5e48be717da068c5ea86a10b6e14ac77f95c11e6901b601d8043121100ee01d8075008601b408a8eea80db007c01d806d008601ec49590650e5607e203dc03b003e28ec00f8043007601b403a807b0e56049c0fc869d175e15ccba241f9a0c607e2093c03b003e01b4357872b00863e6428c81272a1646f42ef831903f21a7447a894311fa03940ad96a083f3469448281f880f723ec0fc406d808600ec036866300f604568fe8bcc80f7010c01d806d0cc63baa036c01f008600ec036803b00f624aa036c06d0e5625048d288010dde1bcc42e91c30dee1aec6cc867d08e22f148228b2e80eb198c01dc11500ea00ec0218f05082616dcab785b117b104d676e8e7525ba04e409d89e6822b01d439a80430e3a045409a90092f42256209ac5b71f8616c451e8bd8822b1cd408a4075826a01d401d8043059e2f3c38e97452ba6520c5e9951b10ee1f4c6f38237280d0b3e03a81350076010c395871d059e0bfc99991a52ba615bca4195e285ff010c34f8fe316610b3e03a81350076010c00f871d00722a44ae9856f2906102c5d288fb2bc60dac39088770fa6379c7138511128608dc384870b02b611a410491970aca01fc7e08b991ffa085a09ac07500861cac38e813505fe1a6c7058958826b01d4021872b0e4a21dc40e869b1f5901d601d8d710076010c03a813517c6550c1f59420826b15e4923800480eb00ec2e480430e56007c392887710fe1e6c3e9884726661a6c7808ba912062f8ca0589470a5600e409594c3149e0b3a01dc0431e4601d43958043007604d41e7869d0086007c8d2871720c62f4a09ac04300761cac999869d177e3f8c5e1403b808601d4395813520ca469499986f128ee04ac97992e725ca0fac01d8baf0af22f0a01dc72b00762ccc5ec84711ad904d600f804300ea04d418983ad178615e49738bae875b4bcc395869d10da4694a3b88150de24b9c97283eb00762f64238949d2b7100ee395869d10da20542bc803b17650c4e395812b027251dc34e8bc311ea15e44a18bae826b0aa4021872b26661c9434e887710fe22045d18bc311e623c43cd88470ffa0824a089127078e180c2e684d1159e07a417383130efe355c3f7877104c204d4449912b034e27ac5e081ad0759098639288770f3651a413081d280eb010c7918074879f2efc2b78bc285ff4ad45e8407580ea010c395806d0ebe21e439086f322120cecbb9908280eb010c036872b0ebe21e4390871700722624395878d17d6382c56b406d8d361a745e2404380ea5fb4021823d0e320c7c8b3806d026e2c52036c31f0e32459c09592e100d9010e03a831f0e32010c8b3812b00da04dc17f41f983f2244493385dd0a32610490d43638b764062036c0750e321c8443b87d32a2608dc18f9167025601b41b18fe71cea23fc80c436380ea010c03687190e4221e418f9167025621dc40887d32a2608dc1b1887f108e10a41e782b308aa39d447f91a91a0111568d495e8879f1a645c38fe30412) (q (ReplayFast.packedGroup 6 0x16f43508cb494bb0cb452e4d8d813e11c477c49e58da2068494889e50e9530c6618800d184d33060978c5e992f3b1c94c84608fd3407c3f44c839d3a317a632c13718bd04562dd811498bf51dc37686f922cd282631a8a0896fb00b472c45098a122df20b1c33102c514be38a87ee88ff18bc23f40cb8a5e032a4f2c4eb13c90a7e359829e98af5f3c7ae4c4b8d6e3892621c7150ffd078e0f19170856f1cd415b42ab866a0aaa616c6211dc11dbe1c5876e82db077c0b645f78b9a17da507c0ff141d30ae2e08d8f25e53046660836497e315cc9894b259f121d3247bc6a1160623dc56749c3938651346054ac99592553ca9490b495932ad4a948d0695630a648208d6912b2006400e800d14e21c2c5d792d494e3358c689848893533db48ec8fe32a9d260e1c589a891eb260c47a91a494130fd400249c3a10a302a06ec24101b924ae5f88ac891fb025c04d85a291d714642df90168bb31a843bd86a51fc62e0a167c2cf0bb115ae38989010a5a55bc7f88a0881635b4429980b086af57d4033420182ca38520a3c0ed028d019e1ab82011b62019c12e86630e3a3e3c23b82152df637d471187430b524b941b9812b1d6623aca3b435784021a646d8806711fa198c38e8f8f04da5f3c23b8e0b2df600e42b588df06e6110497282df06ae1a1e0278c6484bb170412e85e71c8255d434394a4840308046d8806711fa198c7c78477138624ac3928db910ed24ae3928dc51255270e12e85e7138524ae10a871d1fce3d4c99983731b7908060338f8f1b62019c23b872511021ff443f88470f2221dc3e988fd0cc624ac5388201189529c66d880670cc623f439288810ffa21fc4238a710ad6541a538cc972bd1080662f8a71025e08141008aea92571a747a98ab11a561c5c4954ab1abc2325c62b492b9ea6320c55891bb15a62c9247ed7f111163884055456b80723e3c35784190c56026471143598a5603d21abc39b07660d64ad441f987d6541a0f4c72f0e5630b2058c3570ad5019e03380391b621adc3898fed016209b4be784250b96179c2998ecd273a053e5b8906e81631c7473b806700723fb41b996ef0d6e36c43898c131ca609b48e18eb3054e41ac31580950161049e1d98c108163028c463406780ce5404b778e77027e3fb46d8871d01622abc6fc83450e2e541c20891a50e5a363447e8a98816354040fc8e6c80cf1abc7f687131d025bbc73b8db10e3a019c5e680b12b7e0dcc0a7406780ce310cb3b967503d21cac09392672cca1bcc38b839f1d5e29a4a948c2a80cf39f4392892b00cd3a0660985d5250a44f41ce4e7d8e6a07e273bcdb102c21c4c35795f32a0e1c2438590cf23d24bec3718cc127f539b699980670e5e1cac2f3939d23ee50a2033c067266604dcaf24e298e4224ac8d241f9a62657ba093c721234a21dc7e781f9024d05f60df817c829f04fc9f3814f1e51388e29584072e1602ae20c8407015511de29597892f2a0584b5a83b1080e11da705d5e90af22d4a0f4c81b03d137d629592df2cd6360c7144af795ee3f8c57d4df182c20ec22a2c54516dd37be09b964111fd377e08282de9bb31b047374dd38d6e0b7a6e6c39f247d3716bff88769b73584c330881c9b633fb400f4d9787360a646dc4d578a6e355a6c4c74305bd35a682080531b4d355eb3f870e9a7307dc0724cd9841e08443624cd59072007a667c6ed2055330e2de950e98cb18ac6df80cf054d310e5a985732bdd302e35086a3165d2fc635086a315812c1e35386bf2a152b2656486a5160d0e161c2846300092fb65938a330ae22c5a5f5c3dd174d22d604c88b4818b279c06248b5812a22d24b3d5df12ce0d925f3d6b917012f962e1911e97b3237c2fc4bd58d76368245ac2af022e22d25e9c027005218ca5e6c6af05b125f61dd897c82c70eec0b183649793480487982da920718bc360890324b12f165558471152d2f06585809f15952eee6758d1d08e234ca5dacdf50f012ece3598747053d2ebe0cc81b89757319c647847118f92a7e9e48a9f0e992e9e86d927a97330a24757949313752e1e0288fd696eb15f47a441ab8d8206ac95e48f38c521ab436888f32f0243143394941a9be51e20d5c94103561d225b8d34d11752da62bb8a6489771acc06783170602372416d84bb0dcd2d962de85b119b908fe11f94c48f871c2c4a0829313e1000e3e1800296c71aa41748272969f40347f996ed04f2497481a4b3b9a520824645422f84e65d4c11789f0966f45845ee4b1d8d5e581c7a64b098b6e34ba51dc6d12f5606843a5829314750566356862903420564bc04b05997e1ba2563c50521a12aa665f86ea954316ec68741b18bda06c4b3d4a918b6e34a2542c52501b529e62d88dc494af0c2ca694a558192020a529c5bd19dd1cce2d3873292831b044a092bc94a31cb43978bfc949f14dc8864a4996ee027c6694a3b8bc60ef2501c72f0e56312212bd0b304ae1d2a4d8c3a114f5264634886930c5e12224b3c5370aba46443a647898f1206ea1d0ca6d074229624acd041009e369a4a0d24f0e9124ae7e785bb024e21da488c2ed05d6400a486ccb7118d07a60fc81e892171774b4749098b7a3a52483c6c50d212416014809b01925c4c1fd85110841240eb9a874891fb1bdc1a285e70a663b345ca48fbaaa616b42dc8cd891eb1bbca6247938f26) (ReplayFast.packedGroup 6 0x4ac12e812f07de3444556872d2f2a4b7c8d290c50e7e1c5cbc08d2482a31214051801306ae556c186801306ae1c5410489e302a10a7e051823b01821c54352842f04ba1374762829e89bb094446e442f80260d5c2178485956236e2217cb831b622cd2186c0451195054635386c104b6054214fd7cf04da2f6211dc6630181079e0f385d518550306060823b003e004c1ab8bb10e3a0a7c62f8fa127521cac99991a5125a1dfc37887171a0a382421b8cf5061a522a14fc01306ae26a2060c23b003e004c1ab8bb1053e206cb178e29110e1bbc42c892d0182341a14fc23b003e004c1ab8bb10d3a2b245008d0717e2235428c92672386142414f423b86ae004c0518bb1047620e40228c5f026e33f41f7d4db224d06ae35391b90d82096c0d5423b86ae1a6411d88390bb200e44c48e532f9e09b446f80e505be04040a7423b8146004c1ab86a504760fbc7f18137085e2f8a1f7ccfd1b622f4211dc01306ae2ec41f78bf1026e10bc59a8bb7160e23ac7b7823b22ce0c845ce43ef8d32004c1ab877b17a200e438c872110ee22043f287fd29e230a400ace0d0476008c00a423b84764104385801d14e1028e051835700263ba41f7801f19121a7424297890b9a1a743958e0918ee50048d24485998229da1f7c3570026028c26e8ab118020fbc63f848512a6146cbca9789097e150c0958139027638ec14585790866314a2a1d7892f2a14ac97292f302e60f5c881828b2146103cb5a451b97521c64a13812b25e606aa26ec357002612140518ee916961a9438a8c5f02564b7c979873f18ee279439691a3190d0fbe051871525c2171409583ee890b0d5c00980a31dd229dc097848518fe15f4c1486a5169638ec5588c00890b0d5c0098a77025e028c38a85c507df230c1f740a386ae004c77480a319121a746328c6c853f22c4af840a3853e0d5c0098c6d026e3ba44a98f6705e20fbc8208da70d5a383411d801d01461c2c5388d132d9a3a3a1f7c35700263ba45a586a518bd0a7e1ab80131dd20a7c60043d380720e7214fcc6d026e3d9cb9185730fb6314c44088d72a36321a11ac6872dd1053e3538eec80eb0fe42a4401380ea0a7c009814e808b1fdc3fc8ccf1039004e009804500ea1c541ab823516ce0e6cac695ab0b820ce61d9913f1e8a32640dc4235808a09440094045853e01d4022814faf423c0c19c404580ea1c54022801306ae1a6434d823516ce2674295803904da5f3c0a74235808a0a7c03a823507a617041f784850d2e4af41d4839f050a48fc3f387e510f21fdca8d912719c1121660e8697257a30841cf94372a350fbe5fc8c5d0d2e4af40d68c63073e2364889951a87a701d41a5c715118508d61ce8234853f198c03ac04500ea540414f834b0e561a6caa193332f42317c2a18b02869733447f18ce2853f004c12880752a0201141a580752a02011400986c11ca63b1495e8749073e0eec14f8c5b1832332c4418209151a24940d68e0919910a7e34c8fe317e2233464a850b0bde0f4a03ac01310720a7c03a83a7adfa29d214fc013008a20e41ab829f06975e8462f813716050a7e34d8cd1133a394c65b952917e25c6c54a800501ca0a3e2ee851a8477369c82092d525863834507801903ea06e4bc68d130bae12145ad41e9996e1b04762829e825b4b0c8998e0c822b04dc1a08639268101162de86a100260b8c1f58115008a0ecc1969273025a2a7c972412d8e2a0ecc196852b24e61d0c6c241158b7a004c35097992f4201141d9832d05c60fe45048ac32792053496181a7050a599458a872b268e1cdc8d1849b0f46073c1478c6908e2082467940458b7a0d2c2de86a12f42011417183f9141207a457091a523461bc458a8b13287e288c58640c18de217cc03a83c908e253bc85c40458b7a1a84bd0811505c60fe41fa83ef06720d5c38e80450026317caca823b048a1ab4154867515c21cbc8d287372666468c3f5906d025e04b4060828f16265b7c1429531258d0a3ea1f93331c122aba060c5f30dee16041e4882d035a1efc3a992c701820a3a08ac6a12f4204542de834b8d420ce208ad7990d42045417183f915850ce6171892118bd0a7e729829f0e9108d638a86a72f222372009c23500260ce438c872110ee1f4c84243398e3a0dac00f82412f4237444e18159156225646c78f1882b3007c3e18b9702b20c846f28bc6846b1a84bd08012838f263c51d401380262b3c38c8aeb003e1c8443b87d30fca08d4bcc942711fe2b045818ab1038e2b7a11ac013159e1c64575872110ee1f9400f83571256509c47b8ab114962b7a009c5bd0d420e9caca823b048a5e6438e836b003e0b8c62f83eb07f20fd41f7863702560ce400987191c1e1c84396872f1a6e21d43ee834b046a13740068121163113765708b0f161a2b0c2df86ad2591004e09582452f32007c5688abd001a048455888f300262b5a1d3c01f074e2b321d4c90313e10e9e2de86a12f32383c65a8abf0e5e2bb45588ada846b1c6439088810ffa21dc3e9879b26da46a495891270eb61d641d483a70eba1e5c0d791812255004e095823b2f32007c38b951b234621dc43e88810f36216c3fe8b33025a4ac489387b3046a197c03184dd107a004a599c72f0e5a2ccc5e78ab1186136e68dc81aa9b630824a6d97d09b1f04dc5df42e385c61bbc37687e0996b)))) (q (q (ReplayFast.packedGroup 6 0x1cfc44282df1ce2237a0c9c611028e6104305949f006e1d0c39f845f042213c40c9888511be039418188c2832708440c6d25505b1051ea4f84df027e00dc00987270d960dcc79440378c1616fca4f861114e2064c25180370a021d3201bd8410c22064c5388f4109be17cc0b5915d05fa44440c682a9087e13c422c81d501ca00947cb81471d6e3be477d8efd1c7e133401b4147807a051c79c81c51f4d051e0a3908921163a8445b8d40807b00d401e8e48832729c47a0915d05fa184422f846909e243cc02590cd032607547948f95038a3bba538c60b0e7e0b6245bc4d109ae421a01bc0371a81112627288b6888f29c42248e65088e399a224c44908963f32538cfc71cc6114c7e44a55aafe2ca411e8b8e80bf188c02f488b8e6e54bc8d245b38d6e188c14c888b1b2e35846b44571ab4e0c3c8d0420b8b6604cc2b8820b067b1f4c410833c8dff20843e99775022b16ec08a4205825e08148e8433d867a1bfcaa042b9861e08f415c918f2d5928ee00b8a549453092c124803094471c2c608492b92563cbc5eb857117d1283e4cb839894133ca47ca81c11f8128061ce96230731276651989d9143d27ee99d86e493cb4af43a685e72c3503f607e94fe88c727949fa86250c46535423149e5a15213a24f1d54515e208f45a549c39bae3bc477949a99a422f8412f8b1e932b4f0c93a86e288ff0fe482d42f58a56101c20c82f483331c4c0e38623053250b423f899725aa0664850870e92b308dc7d246e180721b8416f492d925a15f42bb8b0e925b289c2b78a2a92573cbc52c421d819e03341de417b81224dd20bace47043a05d4807817b1c9505d610e81751c850a4e14982dc81131acc04444ad803212b2483c5bb144d240e2e39210811348046ef8088917f22fc2aa406380ba018c73f47ab8dbe1eaa47bc3312219019e73a806691eb44d41a048f3af8229122d0c5a1143123ae04d88dd81323de450c48cd88221004466897887234d4cb5b839091af1c4c3848625040123569be8031049618b2100c99f040200c2466c1650d0e055c13848cb8d6e189c124865091873b0c6e448b1a1b6150a436d7950866347a41ec5c50c250f361e68d511ed120de3578ee2905b0cc4a30481b8b8a20c23f5c3eb046e222a0fcc86d104e58ec2b88ffb046e07e23f3cf8f25ce4a7c8d647dd8c3a20da3e1c6af11324b9cb7f8cec8f674ce448347978c4636da3bfc64b0c9a016402f4417997e593a202c405082e267a3bdc1a70edf0e6cad546378a3218da3aec73308363faa3adc1371a1d1d6609b8d0c8ea704dc5bb46378c6e108a3a7cf6521625cc2378c241298d1b162db85bb16dd1a4e121824114351a1e19897068cdf360c82f448fa76e123a330c72f0e5629aa31bcbdd29f1176691e841f0aa9175635185d48baf0cb496145d5848653122c0c05121d5151631789b48a874d343154531865a0ecc961452f8b7a198228dc5b11451142604c809505b5137689b919f020e1322242c6b904da394cbe78cbf17ed11ee1dd8cbe885f005c01484212e250fbe360814f257a1d240fe8cbe855b0ab469d43c5861a1fd219cce39263a0a74018430d805e5122160cb7516d2309a11fc6a3047d0a7e1f5863e83571aac1cd82991b4e02a4053847f012a265c30d882f12b61b1423d869282b3056400f81ab1d8a0a7c14c8b2524b20edc23d8bd8853f056400f81ab117a0a3e3608039257a3ddc98184bb07790a2e01c8ebc84bb00e46d180230a6106ae0ac801f035614bc1ce8ec50d821aac12d41a1834244fc3b7844e8357056400f91d719aa056400f8e072a961aac38e8635000a5e6481981ab2fda0a2c38c825c85171c9443b939526661cb45b6425d8e3a40cc39288771042552c36086390a8a1d242e6912121f908ee8eb800483cf1a6c9b541c78902358c33787090e9d06ae9898b3082e700b40dc4159814605cc00982372fda004c11b95950d325e6400f8bc317462cbc7f18bbf0e2a06ac5e3898f02b106ae6f2951b063a0c844408b9705320f120b9c0a3002608dcbf6801f0d4e004c11b9595181605cc0e38bc682e7004c11b8de52a360c8443b8b970fa60e6c1a08e5f1b1d054635386c12a1503063508013046e23d2051c013046e176a009c07b06ae004c0a88ce90e5603040518cdf1fc63334aad899502e614ac38a86990475054603d8357002603040518cdf18c23f8c666955b04ba335c396815102e7469462f90690e2e04bc2bc8ce715261b54002415184ba335c29587150412265434c84dd1562307c8e882c102562a4c97292df2f265e24c1e83d7232a27940b9843d081e0a2a060c357002601ec00f89950355028e009835701462ec474e81e706ae004c0518e9d1dce2ec2051ccd500f60d5c0098cb7132a394cb8d80e50cc633345f89529000a0a3c549407b80260d5c0608151053e01ecaad8c5f0256028c979962e8147028c0608151053e01ec1ab80132ab6011400f8c5f025e0c34893839f0256469499986f10e2e15e477f92e525be001439f874d0b9a0ce40b097950daa11644fd8b3703390ce655a90b9154d0c366938aad0e565e2470491a50b9a5004688407b80260d5c970807b0256320a14fc151003e0304295871506ae1a64500823b96ce00e4be7826d11be5e4416b8b71067256aa0a8c0c10146004c1ab823b2ab60a7c0a88c5f008a) (ReplayFast.packedGroup 6 0x3f4623839b1bce33142b682391052212c7b5854727fa348429185cd0b865f5a11cc2090ffa1e8c1e38a5728e101de03280771a6234b406d8d0d0b76019464680fd188e1d6411c8d350a622fcc47f945b0fb20c2c3d08c07013a51c211cc0db0eb2323469682091a1a16ec03280fd188e1cac34d94f72bfe4bc41cf8bf3034e4f2a0c9c07700c9036e3318d2d032634842d8872d0e2a019464680fd188e56342e48cef122a34d434e8471110e53dc42c839f0e961d3435d85cd0cfa1bec06d41938e2a019407e8c470b825632032c06514a616dc2d885bb1a5a34841958d0c80cb2e4464681931a1a1d6411c80652b36074c3ce87a12a6a0b7688487fb06820acc1e340659722064c686875904720b7469a869f00ca301216ecc8d041234b40ff8b91032634343ac82390a7634c416e86a506f233ba16ec34d0fd6301211ccc8d0e5a1cc43958d212a6a34d416e81ff041208e469642dda092381c67742d9ab36567a0c9cb2b172203f46238c8d14260c3c11e81932362576446d81ff04120e7c55c8d2d0b8a5f6411c883d079a3484396880d19de032c4a3850500360a6c5074193972208f4646830f0fee1f143e984d306820f54677418d8e164af41c589f081fb06340c985b701f9064e0c98d3505b233bc34e818d05520c84646872f141a1a0450980771a5a0824a7b98190e6e448c1cf83a3074a1f6c3ac812f0e9a2ae42e6912909f213dc27d8cc5062a1f0c72b8d3085b3064c69a818d00ee34b416c869b1a622c745958cc5093e2ae448c8c8d04120dd468693b507e2348216cc18d06421cbc891828b0eb1064e95e839f031a323403b8d2d04120f0c49287f7035a1f4c69087e302564bcc3ac418d96560634698966f232e1f5c3e3885317221a8c64682b9206234d414289f10c2a18f20c6cb910642323459582b92b6234d43e886c11bb2461c1429379247d03f603b8d2c81b3008c4ba4077a6ca470c07e8d0d0b7606341cd80d90d821d1c9ce8d3517e604dc39595ff0d3a1a6c03b418d81fa34340c68c4681fb1acc2a040d98d66036468687150b8a4b2462380fd0fa25b9207ed18711b2069c0d68d210a5a5d2a06cc0fd198a036429e8137031a311c0c987131bee35f4a06813f032e0f3c9e1844283270e6c09b85bb0d66304c6d18d2119de14941f98def2dee2fcc40f85d7279644548528d34831b5c8c3e8918711b2069c0d6956b1a4103f607e8d0d0b76063207ec0fd1a622cac3598715084617140ff92c9188e32341209680831b03f46988c8d0d660b6418580230072304c690872d21761a8434d8cef120634d207ec0391fc234342dd8a13128600645e683190e26146406c86b31826348429284250b8e33bc4f280ad138624346f78bf281b31acc3728a1301b2237c2f1874881b317843a440779a623a646774075904e0362032c23d165501060c68075293e182c03280130e7e137c8de8779008201dc07e80e509e23cec6ad856281fb00947cb8f3a80ef1c7426f9841027e0dcc79340418ef2182c39f91bd0b7e527c308804101364314276819309190106020860b0e7e0b740c68037000a55b4293864a8083182c39f8779237a0b74a4f80650026184402090a91e12064a020c611293e137c30585bf006e019400983ab01fa063403a82dd0ef217cc020813f1f2e610401288c680833adc79880771e6e3ce4724803d1e66324c64d84730082350216ec18d00ea1844a4f860b00ca004c07e8037075616fc26f85f31b3e0164251841d1d6e0f5c79d8f331e6e3ce4724803d099e125c6a085771921064e36191f30ad106363088037293e019400983ab09be063402c8326831b527c01b861100ca004c1d5844c80eb00dc26f8075026e25b203ac4df006e019430880750cea007c3bc890c828f04dc64f40658e4e019203ac137194e04bc66c8a7e80cb051c11b80370c1616fc2d484df293e064c31a873300ca33740c68cd280cb137ca4f8037032618d43998147046e182c2df85a900ea04dc3508ca919f6019416e4377826e2f5a03ac6a125fa0ddc03a86fb29e619021bbcca92a6e0b768d983771a1e1afc686419389be051c11b80370c1616fc2d4949f0c22064c3ae8147046e00dc30585a909be527c30881ff0a92527c26f860b006e152c0a382370b5218440ff82dd193a19b409f83410fb21e840e984a106e63c92336c987104a184216ed49f09be182c2df80370a9619b40a3861107e6268c16e88291ed615d44128a968cdb33ec66e83f31965152e0a380370c1616fc2d484df0c2219b467d8cb313be04dc16e88290a9615d45558825b0820844463466d89be051c01b860b293e1844336875d8d96610409b86cb04222724463466d846e16a40ff82dd10525bdc2a4cca906821f643d081d31492092c1d5832685bb08dca2041938e663474684818d8a4a04dc9e34147806e182c2df85a90e861cfc26f949f0c2207fc35d81470e4e1ccc0c68ceb1a3a34242928137251a1524947809d104a20a45c782dd10ba1e8c1428e79215e311400a8d32831b1844a4f84df0c1600dc0a387270e6616fc2d487430e7e07fc35d818d04821d720c6cb0b162e2c7c09b866d0a4a4a3403a8ae7013a2f044128da705ba2174b948b2c828f00dc305873f2bea541c3269223290900de3058611028e084439f818d0c22182ca4f81931d36051cc2080370e86)) (q (ReplayFast.packedGroup 6 0x3404681837505521d3c67f87170e4221dc3e996ad161d076e0ed8c270d3e1cac07e8b0f061e078c54d81e111b5078e395869f2c1a03f468191a5076644fc38b8cfe83c320743fb41db85722c3a0b4c50b0297237c97d410f948608f451640798b8e004a031cb27190a34bc5c482b9188100d6596872b29ee2c9a008c03500c640041a1807f087e3a140b480111dde078480a403580fe018c08b810f0d0e1c4c02889e7194a4514126899f21b60d842af846724121192008c16900fe3a140319389022e043c80083430c6a10fc11291bf119a3bbc8549043006a01e41a3814b0ece1da4812904b22de200c172826300220ff4249846282d3078c0b3816100c601fcb4a8117021e1a1c5dc894302d21f9c280932522ba076c7e041e380c6043c5dc8360821f018c800834300fe10fc04b80990116025404d8eef1d0a40548258f9501d20bac0f09695021e07e47aa905303be044c26c41e1a44a01e2087c161087e01fc031938903c2400404c901505d63a1404a8eef01d2025c7ca809b20965fc403087272d2a07e408788eb1ef21584457904f20a215f40f141f98136412c04c9015012a3bbcbf88017004e045c11b86df303e603c826824d092e00e4751899d123a16a433c8fa483c3026c82580951dde5fc404c88c914165a547bc86df1302125c8264063822e01fc21f822303f2195421b8fdb0686018c10c80970132025404d8eef1d0a405482590471f2a03a41e884d51012201c87188951eaa0d6c81d81e10b05086638981f90c42045c1118fdb2d2225e4ab641f9822e3fbc9a580d5044623349fa81171fde4d2c06a8223228e4d4438596f911ae4b5c0b2805100aa037c067969f179a25ec1c88219036e0bba0ecc1370699045e0ec95f30c4e1c2c38495070802104435795f51bce0d5c7f6807f0e4e5f3c2458e1b308a045c0fc86e306de0f144f3816506e60d941f9c747254d0f1604c80951432268c76689df301e25dc23885a120390dbe0ec807f0d5e57d4af986271c3647d4c2241f9a18247a436f94851f3e1d2c1a983cd12790766a8384112be61c9c6f38357119e279c7c78b171fda2cb438486af03b21464a8585dd008107665938b0b0b721a7439581f91466056c0698565163e0bfc2e68a8482db045c70990371d5609fc7fb4149855e239a076c0391ba501fe03f8de706ae1c9c38995072be657d47c7845908221c240a480ed13ce5c340ad81191fb20dbc8b681050d965dec5e68bed1e4d03b603f95072be611640a486af1bce0d5c3938099004a02544bb83c511ce06449f3407f8e4e003c02581d900fe025c04c809501360324c0f97f122da05ac44b8ecd00724d3c75186df079a0d0c0b080ed23ca065caf892e70b9503b6800904d20963bbc80a8f951eaa133407682eb02d90f3604d836b003e412c4ef8a1908e2268a037c5f700de424a03fc07f020a3b7a03fc07f0096279c9fa845d194a076492a92fa83b31abc03f804b03b2279c9fa845d0dc50766357804b019245b444b803903b2116c37141d98d5e1b8c85f93f50e121c2c0a497930fbd043ea54905280ff1c4c03f84590c8e355a03fc00f087e42a403f8687079a05ac0ad801f27ea0524867845b0846043c827904d1eaa3f042fd81d907e5108e22d86af004a2f721f9c4ff23150f36007807f0d0e42a4016938900961c9c900916d01a2041c94f86b71baa122c900801f0223019480088b91616097c5e5407f8a6e00b4012802b001e012c3938111086a116c1e68165133e2e541b281fd0e8e0dcc03f80e505f61ba21e6c727079a056c1b743cda3ca1c9c1b896d72a090446015804b08be041c8b6815b02210f16329864d082210ac06489e68757181c80243a5a5f6431caf9411f827e04f408f855087473c241e2438185d2580a1bdc21d12b90d9e6c58744857b32fc1684239861e08f439a887711021f143e9823905790d8e704943f06890cae185876506f50c9ebd08ae4862b394c072419387a6179c1c040fd9c6a16a40c98e51084a262c4ed8fd301fa3c1412f831507361b142b88f7c862b16a4432954a83275404358898b01fa05646ae90131fa616a4a25873503261b141cd975f0c0238d20c9c0fd1e0a0c7ca80954b1c0e41141b140fdaa020c5472885a901fa512c0c98d5c862b16a407e842483275fec71a40fd83263df407e8fd31c6a0c3c11e83151ca2185c8088dad10ae1f6c11cc23906810c5607e8fd31efa38d411e830f2a02601423a83150f6e21dc141951b00e63574864836712d50c5607e8fd31c6a3df4a809805047a0c3caa585a90e6a1f143e982bd068208e4440951b1aba43241b38e3c84731ff40e491b081fb3df407e819380721b1207ece3501fa0aa41ce832d0e7a552c31096d081fb08f415487351ca2093cbd08d5d2c1a04fc10a8f0f12d5036e09b812f14fd01de78d8e4904f63c7a032cc8d01fa311c03280db1a1a16ec0c98d2d04121d6403b953525e251c40d3809d0ede2fcca2d95ff06161cac6038d3480ef01dc03280fd188e08e414c8dd88473036c3ac8c8d032634b4104806500ee1adc68685bb01fa311c1cd8d350d3a33bc5958239046e092c1a087d90fa61e843fb947127760f1c1e1809d034e0c2c1cf82db27964f244c2935306d61c2ca0693a51e3a389c1d5827d1c8908e606d8759191a064c696820900ca01dc35b8d0d0b76) (q (ReplayFast.packedGroup 6 0x386ca4b86af003e0dcc729939d1d0a3f04828900120961e24a4a805d03ba03bc26b80931f2a40542c482eb018d03de0bb8357046e20e42ee9661003e4e743a480c301ee147c486870104621c5c9ad91a481ef177441c86af003e394cb30817706ae08440bd818f008a1bac5c3914506e6265418980f685fb1b3428686e285a34c4c53f424d955633ec2ba8cb284231abc12682cb0bba063c00e821085975b1c326424d82ee063c35785dd008a18342e2817b0e2609343258727083a367c0ce81a506d60d3c1ee424d831e17743578625042318844ca948482f7063c2ee8177008a1abc389817b0c9a541c385804d070649da0bdc18f0d5e431c02586eb0a3e021207bc357068e43cc8268e85202a3f04777905101ee1db402e809109a2077440c881710921dac0bd82ed21be400481d828d06b6409a0c7c5dd0a321abc0c741ed8d3a3e920ead50d0dc505de0228378829300e46e4404582921abc38980450c0e18145ee86eb0dc61b7416596d4808b20e4357949f031e146430494b5042207540bb81ed008a3132118c9d5133224c42d78fa4808b0e7c0a492130e4e07fc41c935b00720112107c9132f4a252a022c701041e007c1188045078508c69ce88d2841f239c50c89a31b1a277a0f6c6af031e07540bb81490ef21b94165926883ab1abc38990c2831f0104371417783aa05dc0c7970483ab05dc10786af1072527c3a1860b0a3208440a481d50dca0d1c1658eb1140107560bb87270d5e20e4a4f87430c161464108820f031e27943bc814913721b7c00f86af233e0e04b4a8ad9165a0bfc7a8947f007228020bbc039073a05243a1860b0a321de499a818f0a1a484ca4f872710721abc389958d107e084c11881d503da0e64a28870d21e2007c7b4817704d2108a0c7c72706e605243578839293e1d0c30585190422083c0c7803907a65ccc867931904625abc6014211895e09320a4c7270bba05240f8c0410e9105260f8820f0422181c304851306ae14343a687491a8a257436f8c4b012a052215ec6250ca10936a5a83da83e30dcc0f895f50d5e181c32694532a0d07c6aa882bd0a021abc15e824d0c9a57d417e86af0e26444477191dd2b1a35640f88ff4857b1abc30f932704250a56352875e84d35d8c54b424d8c0a01020e3c237002506ce35389fb1cdd053606780cd014a105a01ac03515e5029e2e18e070bfa053405385c30d62093c21281b3038e0164126824f0e2614cc86d41c7838e4a720d9c5c3029a029c358824f084a381c8a2809b1af608c4500874703661b8a118c2252765071e2c084c6829b05340e385c31f39071e0da80970c59053605381c71b6608c40a6801f057905360e38db3029a44f423e8d7b301908c60e38db3029a44f423e8d7b301a0b420d9c747127a1b920a6c0a7038e0a542e1814d04d2145c06f81b3046211242d142958d62170c14a4269829a32fc5ef85c30d624d7c1348707070e1d12087c693021d09a6358814d0a2e141c65f8335075e09a41c44393aad208244f143898e4e5b4a134c2691c350cd60e38db3014e007c15e82d1a3ea3fa215ec72714a90a6e52a8fe8829b1ac42e184c5014e053214ac01712022412118c1b32a4e1692065c0cb1429071e0e384810462166c89e42318d62029c0e3848127660a6c1198231013244f41f286b10bda32fc371874707261cf438741c78d62170c0e3874507124d7a0e3c6b10b861c142d2859f038e0b44283851712c62c4437241c78e0a170c2cf85a5038e141c28b896316222d720e3c0a70b861ac40a6d1c907f5029e35885c30736071c14a8f63084a1d144c48023029a0b7c16b80a705222c4465f86e6829b0a5435885c307361d1421289891ec6071c0a68291058e0af20a6c0230e0e0e6c4c486b105b6053405389450dce141c4ad4295838e0e6c35885c30b3611e419a874507361c1c0118ffd27920e5c4ae80a70a2e0a5219ac1c708fa11e42cd809b07361ac40158019066a27e47fe839712ba237c05382df0b86109480341c78b8623f40e388ac852b0e6c35882db05be593c14a8a8088471b2c74843fd932e5b421e8c6231ac6092412597f3090e00c21d2c209275a1c941cf878287230ecc1968c0286df394c35886e708f61d2a1b0c8a3003d0b96b58969484c742fc1d242198e12191c2ab41e3804e026400b809b04aa1ab434a41e1893a3a1a0edc7271a0607845e7871903c633f40ed8c27284e1c8443b87e5149631aa0fcc4fd06ad078e68181e102b1076e0f08bcf1a0613f40f08d0303b62dbc2d9801e83c3078c0f08d0118d6340c4d781f90d32499434e8ccb1ca6276c3a58cff073e0eec38b8761197e55220fcc1e11a021cac68180fd234a1c5c67f89af13b607e20f1c1e11a021cac68180fd03c6469438b86c719fd078e68081db16de26bc34e8485199507863608d0303c2309c0ed8b6f0d5a078c67e8219050a5b7c67f87171b4a2c3a10ccd0318d6078461381e319fa26bc10c86a11996394c3a583ef073e0c2ca1c42199a06078461381e303f333f4bd08b0e83c739bc14281e322ae11ac73782850c461c4c0ed8b6f135e03f43cb8e39285a33cc4cf81ad0e1e4ae4291911683c70d5c11b91970fa21d2c8c38dcc83c3076c2988b6e83b731ac0ed8bcf0e4e340c38c8b0f0e4221dc3e995a683b7078461381db04a234020f0c72703b6) (ReplayFast.packedGroup 6 0x4ac97982c0849714cc38990db0dee228435b803904960dcc4ed97cf04da394c46f82012f22039476f940d2416350a143c8a1050e121451a428784fa298c7038a6b0cc21bdc02f869f1db109f63fc88a10e5a0114729805f0b5609f42428a350ebe1a7c535839914b509f653688a113b629a438b872110ee1f4c022805f0b561cb42c28a5f06ae08dc14a8a35007209241258ea306e6235c2e593f70675078630b90850482495a0eececb09b603f208fc11f0ab101d609b82410682365403a87d8829b1c9c5458287151200143118045029a077407e834505a105366d7872706e62a2c0a68a6f000a0a1c54488a50d8237644ed874b22ae4d4c543839f260240040f0871704fa1d82143c727050d121e120814c850f2a2c452826b000a276c0228a8715061c5c7f1828714fe1a7c34e8a39051629f2241c84f048227f2171c28d1cd6053639380c19466030439a814d145a0b8c51787cb07d6122c24142e385c6121a245c0c12ade146a243c14d145a28cc5188483147a146c0604483920e0302171ca3301821cd40a68a2d2b2a08dc06080130b9e146a060c7271466053451682e301822892171c72714660534516979914361ae41718a1f0736272c5138d4b027e5d146af805d12590b8e3938a33029a28b4397832109060b8c89183eb025621046a54483829a28b4bcc8a1b090628ac7f1828b144d120e0a68a2d0d3628c40ac979903d2286a0a6c045029911be3968c0485572884223414d8e4e28ac5198487029a11bc6b88435144a0d5c97385b5025643c451992150c4628c434e8c5e829b121c519814d143a1c8c11b81dd0c46007a0a6ca33090e1c9443b87d30906227424b83b3029a08dc1558a252ffe4af451842ab9466121c39288770fa6122a0a6c3b306ae077473a84130b9219bc3118627055600c40a68f4e892f28cc50f89d911c608dc0958e7506ad120e38c8717143a28bc31081dd2aea120a245d02d25d5121e5198a271fc628aa241c58d143d120610a8a2105fd11f648b8fbe840f5fc4103418f831e378a0b7c16f13c10a4e3568292855b035c156447b8c52151222dc5af08b511e63528cc2888b14b422243ab82160eaa23ac5ad2ded02be76e80ae88e71a9c95f4463931a03f2036c6b100d90c2618484ba88bf178c5d940c58e26031222ec5350bbd0cfe19f886688b71a742534445805a120a221c4e71c590ace09b8525035a1fb4b0884ca856316dc15882b32b4110d6393842b84d62c042158af511462bfc34e80130b7a08dc44543d1865a0f446e5442b88562bec0228004885717cc2158d71000910ae57b8b00882f1d7c1a6910907d6193c1a043fba00e06e20d9c1b31fd90fbe31197f11ac62a040cc97f287b759f45f440899b5e02221d7d7cf00721b0495e8f770976237c1f741639ca6250c0b1816887334af489983ee870f0dac9c5438187660cb4add92872b55038631186a92d4e086c24480e301a203843d943478d8237648ab82851b9a2792193c0572a0d0a0e33f94932d91081e1e885b2826b33e446a405f870e249c02f813518765e643c68b3e826b0f6c02fcc3d0e2e1c8443b884f026a076c02f8207046e0a0c6f3838118750a0e60e8357068d081e39088770fa604d4a0381da826b1c9c6208135040e30ec1d79799167e249ca8d878d1879081e02f8727188254747c78c3d046e1c5c47a413580be249c09a8c3b0f86247a09ac727188204ac02f8d6b01463072039c1c72b29017e3938c4100be395407e931303b5019e029906a80bf081c60783270e4e310457283fb187a1c5c38f887f0f22017c11b835700ce04d40958a6500e606141018bfe80bf1c9c620832707f630f438b871f10ee1f4c103805f205a019a02fc2830e4e310419383fb187a1c5c38f88770fa60cec1a0831d0256081c124824b0e4e3104193839907f630f438b871f10ee1c4c493805f187e000cbff8c1c85071c9c6208c0f15ca0c9c1cc83fb187a2cfc141830f17fd0a0e38b871f167e21f43dc8281050609640398bff14ca1c5c38f88770fa656c418e96ea87f70f6c10340af8b9202ba1edc92713b50e66393839918810c9e1c38c0f0afe299419383999736081c1c4cd7103f10c9e1038d7106ae08dc2958713124e0584bca83b1242a436cb48831d01560cec1ac87db08762204a8d8c3c840f249c61d83270e4e31040ac838914ca0e6472a85c913a2081a1ccc72718821c9443b83db073230ea1edc327025604dca0581da875f21dc1ccc38128290e266078727188215fc5ff872510ee22043fe887f0f221f4c10183c715a62b92193cc0f187630741938b9b15ca0fd43508241286a4212193c3271882303c61d8c1d07ea1a8457282410c86215c3ed8341025e58345324327983a30ec3508326870f1c9c620438184822b921a3cd9b18750cd670c84451c2109861b9826085ff3f2c7e284451cd10bf668e8241163d08461208a3283bb4b741ab407b892601ea0c7c0a720f505ee311889882f355341d9832d12cd05de1b9801080bb171c756404582ee1c4c357805d1826011441c9717250a00e428696ce80bb1c9c02e40c781b660ea02ec0450bba184402e821106e501760bd86af02ee20e4a5a805d042217740228e851f82412c07b8179018e3ca207bcbc51575031e1c1813e80bb03dc9be817b107205dc10885dd008a1abc2f9966105fa))))) (q (q (q (ReplayFast.packedGroup 6 0x5cbc22b80d9010a036c38a91f90e060594015853723d600f441685650662038498887472639038638187391afe0d9206dc1650a6e47ac042803d105a15940fb8c9901b64b7c25f874307662c941c0874a81b702148fc81650a6e47ac64c843f0475031e22c972e810b021408b404782ca0cc40158261304500f6023803d02ca00ac29b91eb0662031c3938260818f0594198927106bd018636b86b4808f00f40168047079e5d640b287152e5e17246fa927100b714dc19887ff0d0d011e389803d02ca0cc409f84130762153201ec02d004a00ac68f805b21f212b40238019004a00ac01e405b80b60184042c7130c8e5a42030c02b0032094c02dc1652e5e583422b85370aca0094015801901ce00b468f811723f2016c19896d30e8e549202dc2711da60be43744047805a00640238b7c807b1c4c2028e32805300f4be7806100ee016cadb80290bce195c9ce8afc805300f4037802900ee1abc02d827d010a043408080db01c2276c13680c70dc9038602c9145253e02ac20e40db8e2600e40768ea304925e2c323877f065a22ea042c02904da5f3c0a5802904da01bc01e8077010a276c35786e3018f57cc38586270d12031c393841908ee1002063d0f90b961094741839c810b09b4be7871300b2191c97d969111be02ac8a1405baf9e46e49de805a80ef00f401489db1ca6021403b950701b646e406340dbaa0e394c01489db010a1abc13697cf0e4e036c07088df2c465b4a070c0291ca6276c042807725f5036e729802913b6021403b92fb07660f4c2128029007a0184393950704fa09b4be787130582237c07f91452d9e4a7c0db8fb50b9614acbca87f506e60bba063c62304a227c40a782bf01c102de31283e8810b09c49a5844080ef01bc014806104fa043408386af0e2601dc042874d2bd60d942ae816527ea194c05b86250fea10d497280c6810b00a4030806f04fa0434083808502c205948c890c92d2a1204215408580c202143a38f56810b00a413e810d302501de38593f480c300a44ed97cf00de12d421e862527e900f60148e5304da32fc13e89db0d5e5f3c037847319f24bec371843d01fe3b8c6ea8405007a058435e95ea807b00a4729826d197e5f3c97d89db00de33e421e86590d5e11cc13e80ff1baa104c09f8ee30582121401e886901b500f614a80771e2e3ca443892b721d23d4c1438373029a3c840bc82890f6100a61368e5300de025c0138099002e0094014809501360324bf880e909263b7410782a9010a085c0a1823111523c5c75b8e491e6e3c3479080ef1ea6075c01e867b00c21b1c79e4061a1c209c478f8f3300c2135417588928463009400b80e91dba050c13680c9042e01bc042940e841f032400b80270d5e394c037808511d20c6c32d8271116903a607480c92f9e01bc29086af0dc61b1c11840e98e4e1c0401c86af1d460324be7806f0a423b3401486e30d8e4f0c2e580c9002e009404b826d2f2a085c1b9813d141101be393806f2fe2603c76682c5073e1abcc0f83c506ae08dc21083f50e0200e49a7830b01d21044973812b041e0f04a0a87f68823104434e89c088431884bd343c588c6603c04d893b1432268c1e2869d12b10b1603797f1012a1c9c89f874b0d5e607c35d83f50e0200e4284888530961b7c03f96d3046e119c386870b084e03a487d84110d3a282c1628a18882327bc4d143f580de08c639397f11d9a603c4c983f508c6026c1188959078908c6231899306ae08dc8d2871704610fd6231980f126224ec49a891d0e2e1b22037c06f2a0e01bc1fa83b90776142c03f8468858b1c5c390887710fa1f4c42d82c506750fd61fa870b0c4e188432287271c365b4a200c37311ad0fd603793f482ef03ec230406f882210044cf806f0e4e5b6489f8e530a164bec41b96d280df01bc1dd83b91cf501be38983f52d221044200899f0e1e148c1dc840d01fa0fac39395f3046e05dc514807f02c249b4a868467033a156c095806f278e076a1fac647022d08fe30b823e844f089c1128baf21ed0c56882966b2962154a176c41b0842014c2cb407587ee01d2075c52b25ca159c075856485a300ac00c910713ed07160e29758858325544b742ab8e6a565214ac215055610d2143c287146e0824520428784064202110c3f5241d070646c81c10fc507160158025128e12b20e1c095128e3b1a089c31f231a3efa074c097012a3ea477e80e9038a3cea074d04f01d23d7c04c902106aa0d4c48880972c3e025477e834322b240347f98b4f0f5e4c5a074c0951dfa026481080971f5200948278343112a1e143df82871e7603a41a890672c3e0bb498b81c31fe6435c7e840e9812e3ea444a878b22a61e143b987bf03be044c04d9089012a3bf404c90210192022c013900d05d6453c5a7886b245e0aa4753822101d221cc2368756850f025c7d48095038a3bf20c3c6170ba9047e2098003030e015408f424b8e4e07e653681f914ce121c125427daf9e09b418a424baf3228d401c88a10bb6565452f869b14d60ebc45e911e83f329b40fc824b06ae08dc43c91092a5a0cea125c8790e421c9438b8a691ae2520c5308573029907e6536824b03f2011402f8a47063e1c6413e8fe314c109f603492ea83f3092c52381f914d9092e536827d14c61bdc02f828714be0d5c2da8237049628d43528c5f2596) (ReplayFast.packedGroup 6 0x232c44f83a30155039e39f8039086602dc18682df220205dc64b40cb919e4e2c48740858a563b5c92397bf007a49cc39f8011007223440658085086e4b94ab7804d0102007c39380e186d60442065c04d007a55bc9238011021a1c9c18b83cd18ad021601e92e527d606242324081ac2e4314b0d848d08c2019e2b480d10101013601c817b1312013418b831918ad013601e92e5248e55bc021817b0072262450883592c3a10cc939873f009a1a2c9028dc9220205da026c03d118a49ca021c02f008500f601e8ec50e4e491c1ff803d009a1704021854f0a563b5c008803102b654141ff852b1dae491c01e804d0b82010c018815b0b8a004438a8cbd277a019c14c828e80cf1ab401c92411322230c4d690ce80871ab43188042809b0d2c01e40478d5a094c1148043852e038201ed247008600f42958ed700721c54076404387fe103401c804313123ae2021c03d07fe10342958ed7248e00e438a873f0a9e221431580cb02b647ac168873f2dd20a9c06784bc807b10342958ed70e2a48ea008c03d0e2a011c033801100860134042852b0cd102169728055242a37b429588ef23d5013638a852b008e019c008803d009a0c345d3404d8a56019c38a9315007a004402685c90816004401e804311124b92026c715007a14ac86d80112aae094a021c03d0022019c021804d2f2a10ec295871521b63c24803850306b10136bc4979509de1c540aa4043af2a058401e801100ce011c295871523d610cc5d3403d8022019c02380390a561c540218161007a03a402691eb010a3b5c073886d01db1acc2a140e9807a010c0b08067007214ac38a92e50aa204ec39f88850c5611749a68d1e809b00f402197892f2a13bc0b0801100ce00e42958aa52eb2087c1eb88311a3e00c4b5a873f1886014c02695eb05be25540ce403d8086058429592470d72508491e84150079039e5e9870e810b491c0088067008e00e4295871525be039c97292150e7e103c042888517420352065c03925be4b9439f840f110a00c2021c04325c21c9c06585c9042a004c03083731f81032e29580430aa5022603082fe80871acc044801100ce011c2958715242a010c065822d0c661ffc2b340cb80ce4854044872706e6174a021c06701121c5422e403d80722214033852b0ace15941eb96b50a561c5401e80428113022402b80e88157032c11a408982ce00e4023956f1aa223bc00d804f0ede5ba2008c067242a02246f8927100210226295840d260e01ba008c01100ce485431286270a563c4c35b8727008e00e438a8e152276059407685c50b9217041f380ef040202ac5148e310112045c02780da822f00e403392150c4e14ac789913b0e2a38540b280ed0b8a172407780ab25c903be35b80170192035c51d88852016148432382ce81db1c54033852b1e2638540b292150d6e00e407685570432221405540ed8e2a019c2958f131c2a059490a8627227604f402a832681d300f409e40d58c662e9c065c01b0a85012624684ed0091019e38580672eaa019c198832f065a011c01c852b0e2a5084972855107461cfc11a406780ce0cbc19880cb012a00c4055830d08060cb4023803920e202b2065c06706620cbc01c80cb25c204f440d80c901aa4d3c71b8e5e819700a41978047065a00e4835806704a5026e01c852b0b921ae40658edd1e125ba2033c32f065a011c01c805900cd012619783311b2200c2023c047065e0cc402480e901da026c01883df2f2a04f2076c6ad008e1c2c360868e81d30124356871500ae015402780e90b921b8426440e98e4e012402a8013027607cc1b9805b842a01847e04049a5e6016c02380490e1614ac4d286ad218a4b9420790a3101d016e024805b00b24b9202dc04900b6014c97240e18d22532434a405b8a5601244d280470026038407492e10d5a00e414982df25ca5e5400b832d0a56103c026805b0ac6159c0b3834f126e0c4a070c047065a012400b8331065e1c2c35680390b8217a45a1800d0bca556456e808391be0b7a024c047065e0cc401c86ad0092221401880e107ae03a4bca870b13561a3c073905f25c20cb40098445042a016c030808281d314acb54872881071ab40748083088d03a636f8ec881074f146ef808281c3011c19780390d5a012444288be8093011c38580e10091039e1ff92e481c35fc40f14049808e0cbc19880490156094a024c047065e22fa023c047242a18bc31186310d5a00e4972804902ca059ca2f88850062014c16f860311bd0126023852b25ca485431180390e2a11ec042840f13120f62023d2150c6218bc0238623089e1ab401c852b0e2a0e8c71888851a3e0f6402b8049009e07ccac089770d1a1c9c06dc013042a0dcc03090011f6e3eac7308fbb1d9e09ec24d8b0a80b732cc0a68c17040a32ea023c165242a14ac2b2972f09de0094311844f0e2a011c51182fb06323532023c165005a0094015852b00b6021407a91eb0e4e011a02dc727003200ac012802d01b60d64043942b042a401c0b283310a561c54023837300b6055c343835f28c61fc4070801300c2199c00240e183fa009458240db805a0064295803d0bb103665798209164d031e3658f10810b059406380850a6e159401e882d005a0064b9791eb08ae036c39c87150e221cec8fc80e11af6131406c93b9033a011a070c0db02ca)) (q (ReplayFast.packedGroup 6 0x1ed2000c083003e4ebc000800701be0ee40be4007837e4ebc15391ab00565b0c1b24001a75e0124041801f0e421c5c3408343000e0a8c715800121de523c33940018552002400080bd011e024c0cf8f731ef60b0c1338f8b0f5a09e412340078106007c39087170d020d0c05a80bf017602f4047809301c60ee417b86db0ea203b47b98f8b1ef6001c13c8f4304ca15847cd40498106007c39087170d0201240748225275e0a948b4977d2d7a0b1c06f80e302fa067c076d0ef294e19ca074c0830e421c5c340808f0126023404886d901ce36a475f8f8505a6451424840e7812602440df81bd2e5e0206877901c8093020c00f87210e2e1a040d491690f121cec041801f0e421c5c340808b011e024c04680911d7e3e1402884b70092123a03cc083003e1c8438b868101161bdc9338cb710c659940d48de9037601e48b5808081b7024c04686a125dd03568368928807f00fc00940d18b2644f205bc2371fd902b610d818e815741b4499409b8f024bfc9524087ab5616549ce40838e4e257c0478093013627cc2db92b10f321e8c88a80ab13ba1cb4043858f11ca1734041892f142d02ae4af809b13e64ac43cc918720da24e43d185b7014e26840558a050d5e02b450b872b0d3a1cda056c9a10f32461c83689390f3e204c3e38093011a0244103862311ca1a9415d947d08f102ae04d89f30b6e024c04893472372285a04dc09b0dee277204dc08f011a16142d8809b10761e8c0e881cf025607fc0559141138d02ae2e2883d02423da483990bd0c1a44140cf409b8b62023c049880b0b1e16444e385cd0a4617141c18529092a5ddc9538212810f023c049880b003a271a042d0391f760efc81140838d3e1cda040c3bb011603941a1808f012241f47bf895101f603fc1a9835110f5019e0338fe318dd019ebcc815900222d32029c6c12f9e46e495e8f77132224541bd404f8d62466201ec7e3049500b6633820919c9007638a8011003a0a3c012c01d00721c543f787150a56007455890db004a1704ba3894f1c81009648a801d8e4e0066008801f0cc6004401c804f003227d44b0890f2b960c7c104839f0faa1acc11b8884803300640278067128e3bfc00e8319007214ac012815f0a2a1e9c6ff80e4804b14ac2b285f10bde237a00ec019009e019c4a38eff005a00e4295801d004a014c2b285f1007a1e9a029c03902be056c018803d0f4e039421c8562807b0ed4148803c804b1acc00c802d009e019c00e8025128e3bfc068848d00a600e49f0405380ce00740ad803100721adc4f38407016e0b6c90a856128a9009600c802d009e019c00e8947004a14ac38a856700a60f5c4cb89f7083e3c4c4da40538a5600640278067005a007401c855101ea1cfc16f96ff04a5007601c852b003a59ac1ac873f264100b604a8019009e019c02980250e2a0204041802d185a27da041c6b7012a019c02996ff0061020600c804f012a019c029802501060202029c095003a014c1ac4083805a07141ac4081812a00640278067128e02b40808025000a070c018808107ae1132040c019009e025403381c3128e02b4080802510d20012033c0250a56006c015802f2b6a0ccc2ec8a4d17421704651404f803200e4295871500ce013c00d80471161013e00888f10106020404a8067004a00e429587150386251c04292e501ea370c055804f1c3e10a2042c095128e070c38a968b00a63a6c68f9486810714ac38a8b708103019c0128011007214ac38a897705b6436c863808125ca502c02c888d0c8e0dac90a9801066d019e35c8066810304e409d852b0e2a436c04d8253009f1c5429580110272436c09d83cd009d019e01280110a561c5439f86b72cd622342a8404f8e2a00c419b8e5c807b186c0b983948033198c0128011007214ac1b88215007a5b1400c828b0d66013cbc8811b0b3a462403340198032013e01c86b32f223d6c0de403d8cc6018410a801106e214acba3803d009e3c444d2859d025e019a027c017003600e402a804f20d63d1401c86b32f9e020a01ec7150a565d1c3318011004a00e401e80478b92447a01ec061042a0dc42ce80671f76211404393d709610096008803d008e406c795802511d901368e082de808f00e4817804d007a00441b88047081a491c38a8081042a2de4aad8dbd010a007c4a08ab717de04bcaff4085a37224541474081a48e01340408085008e103401c89890d6600f40088371081e0ffc2958715042a01847de80db0a9e3c4406a828f0ba22dc4033862b02e2436c5f58f47024600c206ac6b30072265c48a80d50e1d036e01c86b30e2a1d12042c0390d665e42040c01102b1013601e801106d1011e02392e5009a00f4444808108d23b7c90f4081807a0134972888900aa04f408c8d8300220da41b8942b042a55bc92384e102f6019c1468107243d011e972956f007a013415f90f300aa0044a159247042a0da41b88d83027a373c08c828d00ce490c023406786e2085400f80f700c23eea026c03d00220da4008803d1fca49cc39f924725ca01347398977212e50acab78d8301024314b9a848900ce373a040ce730026038406d810d22fd013601c92730e7e491c9728011007a3f9416b82df212e3b1c6df8dc1019a485c99582e2807b491c01c852b0e2a00f493992e52ade1cfc09c804d0102021428480e706b2) (q (ReplayFast.packedGroup 6 0x33da047ccf501133f8c09b93e880d301dc0558045016a25c46068cab13b60c847f18caf193e1c5c03480ae80ef022405b839b011e3a6405a8ebd00ee32aa047c0b70112001438e808f0116007a05bc089016e0014047801f076644fc05d8ac505565e64a638b7e81772dec63b8d191a3658bc58d87170d3e546c11c91a4811f1c740798251045e05641b5808e816f0224055c0ab016b19dc58e40ab808a25c45ab8c4f1956276c657871723520c3c21a40898112024c04dc00706c1024e1278012811f2f6c68c938b1635023674e91a481131c74044808b873656a4c07832d07661e349a996d28113245400f406d8e4221dc3e9919700da3092040c24115c501de64f814712e501b609b8fe306820f2489a406182660cf2027c3030d165e6a024c4e51a7100f637b8d28801b29ec005c03d157601dc55b869b009e0034555872d0b621d7c411800b01022a5a005c00b001a00f4036400b807a2aec03b8ab70d360034555872d0b621cdc3fe8ab3001601840248493078e0b9c04485c92b22020e39b87a301065442044c03d157601dc55b869b001a2aac39685b10e6e1ff40248061078e0b9c005849315661e8c55186cb180a020ea3882410f9901de01e804500ee2a5c04885c9023d01de01e8abb001a2aac2388045156616ac396869d0e6e1ff42498061042a01241b9839f13ca3eea027c03d15760034555872d148a1a7c0278a972ce203dc39b88010ffa1f244098269095213d403b8045010501de5228ab711e64eaca8c84d2809f00f455d8a450d3e0034555872d009e2adc0228ab30b56022a027c03d1576291434f800d15561cb430c82430b6214eca88920f154604ac848403d809e07e4006803d2ce22a5c555872d00ee3d9485186bf131e0a148628a450d4a1cdc3e48ef5156e40c451940778d4e013c0fc803d152e0034459806500ee1a843528ab7148a188c2d983d1008635fc06083732716296203bc03d001a2aac02781f92ce21cb4128891514b229146b38a32809f003401e9671152e013c55b86a104223e92027c623001a2aac0d680b7287a0a144f8403d807a1b049bc824b0642003455581ad009e0c2c3b2837c809f0034555824b035a22cc1b7804f13620184492403d807a2a8c2e48715001a2aac2d8872d2b1a291403b8ec1156d01de33785c90d56188c2098e4d1c4e011496e970f029a137410a8088807b0034555872d0a4a04dc01e8ab70a7629144c780650c2e48841288a58807b00f429e86231c4e01141a2403d826e0034555847d1ed62964414832d0ffa1f6c1a08237025a0234522400d80ee07e4053807703f200f455b87130dee2acc4598a970b6a023c55d872b0d3a1cdc3d1809301365b4418e912302560bd4006409b8b822a5c37b8ab32e72069c00e89b71489024e37b809186e601e2047c6f700ee07e401e8ab70c46023c048832d06e201e2048c03d156e1c4cb68408f80ee07e401e8ab70d52188c38988b30b8214b432483fd0b82360cb714077807a2adc37b8ab300ee024409587e30fa2461c0478a970b6a528434e83471575023e1ba84131bd62aecba3801d034e5eb4522407786420dd401e8ab70dee2a8c07e86cb2942179c0498a970b864d2404781a70692132c1f580770741024e34e91b91575024637b8ab30b8200341f5840d0826053454b8e41003a13e42da846b148a4e7c352881320b1023e37b834501a63e7403796c4807b1bdc559803d152e16d4350808f15460fe4365834c811f170401e8a970d421bdc55985b50c6a002c9798c2b062a04ac749953528e2047413492d52942092a01ec5c3007a14b4053824b0e5e023cb1c801d1489023e37b886e807b00f47038aba807b1bdc07e872b0d361cdc3ed87a31546018436580790a76073401e83710ef62912046c23d1465022e39b87fd010701848d88a32810311fc00e8aa280f304fc10a8061018d012653d80610785002e54b8ab7157601240058aa280932adc55d869b15662a5c2da872b0e6e1f6c30c801d11e60d04490920e801708447b840019146000402480811336002c43b88110106036c4df400b80f2002a041c001009202044cd86a10106007c0478093011a024442787e51022022c1f5863b0956185437e85af06fe275c52e8932811720cc04593070015022e02480811336023c04985230a5a275c2d785908017000402480811336020c00f979913da23840d1800a810301240008083038e026a024c00100924a94430887910a24e6c1f5942100f2024c04880fd268d01260008083003e5e64470800b01060004024979911c227b4040872510ee20cc3f2808f0126202c4eb80a701550206041801f0ade002a024c04910ee01e2024c8330fca171c0008083011e024c0559799014e23844eb958d10161c544df400b802226fa000c0010106002600f8007808a00a2000c0070d02000443b885f0fca020c00f8093012227fc06a861d076632b434240078106007cb33800110ee1f9406a808b13b50006041801f0e421c9438b868100f2001cb338000800f1c74a1f8e0906c615aca5d40018106007c39087170e3a02d400580bf017602f404780910002001c00480e71efe3e0c1aa837308623cfc0b584c28013024c0488080800f020c390871701ce020c00f8343001202f40478093011a024475f8f851eea354c87784b304ce3e047c18f871122) (ReplayFast.packedGroup 6 0xe2c16d40bb8e26563406880bb0e26563438580bf279216543a640bf8d6e0e6c38596db017a17ac3128709076e1d1c46f83ad25f606d45148c4a817b201437240bba58a5b441c68fb4816b00742e540afaac6019411b8fef06d6400403e80af173e2f2c0f68bf4815f097c18f8af32de62b9a056d7f1033101f603e80d8810b17b43a6407d80ca0f6c12f8209175901de57984b1010901562bc856d19f500ee3938077174a2bb401d8c6d00aa31bc639836b003e2d8c9c5407780fa2bb401d802918d900ee120807700aa31bc30b803b18e21a6c3938b8b18e500ee02a8c6f15da00ec5a2901110ae1f6cb56825117f500ee12880ad00fa00ec6fe40ad807e21dc3e98251232e2fea03ecaed008a31b4120872718e602b45d2803f10ee213c0228c6d00fa1e040f48c70815b1c9c639804518da015406e8c6e80fb01146368b45048601f4639805518de2bb480888570fb6569c1a08ba52c1a489a03ecc6d168a1a8c02a8c6f02622bb202ac94913b644fc636807d07662fec3938c73007e21dc3e98055232d01f64a489db18da01de0ac872718e501561208aec80772fec190816b12921c9c639803b0f1a31bc38b922726b901462f894cd2db100d6003805b014600d41f5801f23ea43240288055162e3ecc56c405580a2001c051801f23ea4324057807d00ca4004022803507d602d402d80fd308a097c11b8bd706ee4f32028c0070146007c8fa90c9015e01f403280cb008a4004be7803507d602d402d80fd0d5e0144172984504be0b04323892b17ae2ce45fa81a50d3e1cac095841680a3007c58b8ad9165a2b2c38d872b0c3a1a7c18f87bd0a7e25a201ac0b5000e028c35787130ca6192c47487090156015401a80df019a5b64993926b003e47d48648076806b1abc32988e90c964a7c4f380510e261c2402a80ab000e028c05b80cf017606e40db80ad014e00d205dd1f505de02cc88889b2816f02ac07288c70dca0bec3a540b58d5e01fc05a9835217e1baa05ac7130ca6192c38497708167075437240af8d5e0ba470d807db04a276a01ac0a3008a016c3578713005214cc76692c52d663ed44ed839f0d9e07d457780e5077a56d40da8277018a007c8fa90c900f256cc03e8035308a0b9428180b32a1a02ba02dc6af00b617040c9979080b7028c0228029003e35c439395b32b0e571402d890f11ce359c467405b8d5e02d402d84070579016e29580450052276c62880b50e4e5f3c21e805b1c3a347c22095b50a9e0f4c212405b98a2276c05a80a3008a00a400f86af25ca03ac20c805b02b6279c326405b86d6016a05ac52b0e26436c94f8055138a4b92057c01f01c102ae3668c5524dd015602a95ac81475fc436089cc80cf15e40ed403f807e011439287210e2e1bb4377971b0dee598401b88390bba198c4858005293e2a742bf88fb0fd232843f0403f8e4a1c8438b8e53005209b401f80fd00ce076c2b98005014634944f4979904fa142c5c28319029e34ac3788b2280cf03f413697cf0052394c39287210e2e1c742b78579000a028cb9b89bd00ce237c285814f16261bc468540a38d8e44fc9d084370ce219ac1ad856680cf1c74b9b979916e500fe01487250a56004405180ab002200a4390852b0146019c38b86f3007e2e0c692913f073e10b4590403faf322e1489f83b3073a00fa033c0290e4a019c2958011014602ac63f9799169102ae2bc8005248e004a033c0290e4a1c8438b871d05e25e640ae803913121e340338c8081471c5486d965122321552044c88b0dda1be48c2400180021d5203bd3e503360032036cdab274101a63588aa88017228c034800b00da1c9c68e86b31702090c3588cdd1a4601dc3598b810486348c39f92df2ace49ca03bcf7119f501b6034800b000a581c39389df1a3a404c032806d0c6e1024ac380770dd61b9428e86bb118e348c34d8b1f0482535c42688570fe61f6c754919701122f8204fcd17302e31f203bc0652b8a0c2c03b80651a461a6c58f824129ae215c3dd87db0502465c4d48089987207ec9ce407793be237c5c0823f163d01b601b89df20260194691869b2b8a03f4400885329ae2c7a005c00b0e4e32ca005c8a3008a01dc03687271a2e2e04ae28d2318fa1a7c044800b0f8603f467d95330f4202d40468cdc811f1a7c1908b98811b027ca394089808a345c1058cfb1f1e491c11b852f025e544203bc72713bd01b621086af00da5ac43938065163e0dac9c58be080df1b3c0374073a6fa1abca4a977d00df0c5c372406da6fa1abcb038e1b02c500de28c91c30bba00da034c07700d201b40028c0d19260d5c0228321046e32ac19d85b50fa23e948c3869d068e32c2036c06d00de30cc60d804508425b8461a871700e6020636081b280e7030c3648c3680df01b4397806f1b32011466b81511a361a74046406f838e465c3ed888100de0f24390406fa32e1f6c44087d1230e01b4190806f0d2e0d1ca8d8d1880df007c390947b0e2e15f42b7806f154e33d436a8d1880db01cc62e86a114a22ff44a5979900da2d1cabc878d234a1c5c63c407380e6028c60d4073864205640398ec5257a0ea41cf8ae9050a0cac0a7407399b601ca036cd990e4221dc3e981c7232d01a603b8069000a491c35880891866248c8098c350e2e0204036408986421ac40478089134e2c3480982411bca)))) (q (q (ReplayFast.packedGroup 6 0xc389871508360cd2011c7050ac6031c05c80c50066144c00187130e2a106c01140338172031c00180330047008c717403381a2031c05c80c5000a1cec389873d0e2a1ce420d84b907ae124c21783cf2a7602d4067803300ce35946c387cd03920b842718dc681a300146f940cf84fe3782063c7050aca001439c80c50dca1474701874d06a65eec8ff40b98e0a02e42b240c5800a25d204ec0050e261cf439c82230189019e001871500ce5f2a02bc73b0e7a1ce40018023013a015c0788366818b24fc127409d8e261c5422b9206804711447084005800a008c388836b0e261c5412780ab1ba100160ca87070e22001417d82f92da50016389802323a6543412791112daa19648f380051a7e0e4c69e400580464444b6a91d30cb202740b08713049e1c4438a80051b6a02ae0448a54800b1c1400291eb00061c4c127950d0156376c2298ddc81574444a8691e70e260e4a04ec713049e1c441b99851079636ec062810e800b1c5400280890139001600281050e72065405b407394aa35d2002c00500e61c440118713049e0f2cc28837314aa043c05581091b7603160bf8e0081571c0c3838739063649a4b66835d003d01ce03997ea813b008c38987111e125dbc6f0407380461c1c00295eb05f61ce438283f301650016011951726a20be401187130e2a1c1413a82710686006c015802f000a0d5488885650ace5ad421f8073028205d46a3810f1b6a364c0b78d7480e71c5417c800522220d543b140058e0e1c540a981412b2e49b496b40038e4e00140228073000a031c07e8389000600446bc4003813a001406380fd00e6033c01f88770fa635540628003025602ac1a040c780e60274063800504d6033c01f88770fa620745a980d10d3e2d647f18d7116a903460028cb916be3f8c21a8ca7047a40b400140cf80e6027400f40c780e6001404e826b00a201dc01f88770fa62074063869d019e0d5c2c68c08819f35c40448072818f01dc60a87e3232e04ac11b93d506ae39d41f58ca72e2a35ba062c5b716b102be00e8088815708f42154073815e00144c3807301822d840558cb3008a32ec2d58bbd13b6028c02d8065198e32a418f853881834df402885b307de42a2039c0c116c2305c0558cb3000a011465d8c59035a0824492839f014601cc3a640c1800a001c60b8321015632cc0028d49008a32ec2d58eaf0146331a055c0ab16c209ac0028045197616dc0578bbd063e03040538c9d0d4a448cbd1812b25e632a2060c0af177a00140228cbb0b6e02ac5b0826b07e2327435290dd063e2d84ad8842a815f001c00240ab815602bc0408004815f01fc00240ab815601dc00240ab8156081c00240ab930e170c3598005026a01bc0d885eb015502760518004809f013c04487271a1d022e05395c4809f1c9c045804f0e6218d40448d2f191e2fd410488ff0dfe1f443fb83c3073e44fc96280651a460304547408b809e1cc404487271a5e323cb2682090dfe1fdc421820b078600341cf874d0b9a50442b68e090016022c41a8c48809f03f404480af0fee1c9c6978c8f0eb608240278bf5063e5e8c9788cb52b8a179c0d382b4809f02240ec94a12a6a4bc41e183eb07f231240e981a7073e33c404e95ab0ede51443a0873d0e86131c9ce874b07ca013a057c7d3103a1be49d14089818a03f4451801f007e21dc3e98821015e022409b811518bd022638e80c5015e228c00f803f10ee1f4c07e8089103a1a6cb218b150482395c1a0808b23ed022639594d1011102be4518009015e0314451801f007e21dc3e9871d2e463f8c09b805f0682022cab440af9146007c01f88810ffa21f442d80af018a076c01d8d071a0a449c30e8717073e1d2c1d286bb05e6197c32e816104b2109c1648566815f031c05180c7018a02ba063c0c5018e001403380cf03b60e9401d40cf818a031c002806701fa4c4a063d6450026093c06386d127821e32063d645002608dc062801f018e00fc43b80fd01122072063cb671e121e32044c7310111019e2b98066818b33540628cb72e36394c2898fa30d62171c37b88390c1e25448658ac6818b1bdc1d38013046e0314022883916ce0222062c0c5008a031c4c4980f07a5031e35980c51ca65c6c65b88df0c3e0392020c7470081031637b801f257a5c6c76286c10e92178c22f82d50652033c4ae40c18c2e187469940bf849e0a6a05dc74d09e61d2a05ad53b05d902be014801e80ff001c028c01f00e601dc9be86b706d602d4032827301961d3410e80b700fe014438485370a6a28a4326407f8d6e4df403b8073016a1d341b5801f04e60194065821d016e07d4be7806f24d60074057871307c210f44a1807f0a6e04a47a5813e815f4df438680af066d02d603993a0815f048c2b24073807201dc9be80450d6e01bc03980290be25f3c00f91f504de0ef4864913f00ca032c46f806905ae007c05740ab91be01a203bc39b008a1adc389806f2b1a02ec03b870b2db602ac05f874d076e02d205fc39b2db61c4cac686b700de01147fe80b591be01a405a40778176001c00f86b700de0e6cbaa91f51e8a5f3c8649499017e030436387472b9605a446f826325f601a417283ab00ed030686488dd04b502fe00391f521925f3c7a286b700de4df413782cb2eaa0e6c389874d2742019406580b711be27dc97d83dd0202) (q (ReplayFast.packedGroup 6 0x1cd400a85c5007a010c6228c8b0406007c5c782b703a61e743d082dc8087000409791d10406322a01ec5f3007900562f9803d156e00040418c45025e005402485c70a262e3c6458203056e01c42114015956e00040418c451a1204bc34c8ceb11f22504021839b0532005411b83410fb2209c23a84a508460b3449f40839a12126464540818416342203dd13f0e9a1d2c03285cd0d761f7203ac137099501ce1d98bee80e303e430940678e7e3622002c00517c90186002838080bb00140b64057800a23da02ac0052ed90136002858a809700140584047800a2dc201fc005223d00a600290a68047001436e401f800a563200dc0052185003e002870e80172cec8e88c4480131a8c9c240018012011400d80010e4e3472000c01b00021c9c58f4001801e006c393801f00ca07845f0800b0e4e006c4ef800100122d4400d877700ea33ea00fd6610011003e00f8727003600245c086a3001d007e002801b00121c9c00f8d1d0d42337401c8da28003006c00087270019006e04480090046056401f88770036004c11b87d3109e505419d812b0dfa0a7c090401b8012006c0148fa3128d00a6002802302b200fc43b8e05001217140008a3f0072447a00dc0050046056401f88771c0a00242e280010052006cac68a3e803700a401380090b8a006a014c0290046056401f88771c0a007459e40298012008c0ac803f10ee1f4cb72402380120114004802300022a9c4e78b5080370014ac68da3114e0de466c801a80030004005400f808a3472000c00f003a1c9c000801f1a3a31f4101812f001e05ac0048b810d46090c1a087d70fb2214c3d0930b00ca00a433785131236253457c8443092100a65b2940319b9007e0228008800304bc00485f3079215fc0008029040652f44e991bb0e3e35dcb8e936f046e21dc43f8323064a01ec3cd87d30f222b4c0c087a903ca007c0e540298012011463b4001800a15fc00485f3079204bc00785c502b200fc471887710fe213c3cd87d31c0a50543c8936d2f2e08dc122807b0002080c5fe958d168d00060c18185030201c4014800107da1cd40e981cd0142077c3c9877080531dd43ca88730396077c0d7401fa1ce06ba007c16b15321c9c21f808918fa09343bb8cfb040601843c7930880131c9c0048c7518fa3f8c01d801f014631dc0119799001d007e7f1803b003e31ec01f88770a1e003e0088b46801300a468b800f0012007c01f887510ee34541e48d1100661a6c85586190096017a007c0291a2e0f2405186c1004600cc01f874b00be21dc1cf87d30fca003a014c0470146011c0268029187255f4ae28d2300ee2e0434f8056808f0134abe8d1d008e5714691869b0ebe027ca7b882305ce015467d813708fe020a02ac04d008e571468e8d230d3655f404f802918722f9c34d94f7073e0e6c89f800b1d7a01944848cdc808f013468e80291872011c02a802517010156026957d005230e402386a300aa015eb5c809e80ab090c35186a70df20cec0d087d700ca214c985404799f601545c0853b0df2011a02ac00513be09445f08cb519ba0ebcac6404d80520134019802318663f8cbcc8c2500222cf2026c0a3003e001c00f803f10ee00a401980c3186e079c6194029864200a411b91970fb2211c026957d04123e943ea800b073e1d3495e85cd1a4617fc34d869d0d3e15ec02a8d1d19ba2e0448c800c809b465c3ed888106ea00fc00f8081004500a602691970fb62204014803f003e3fb40114029809a0c84abe802904123e9468e87d50d360e7c95e8d22809b013417e8029aafa57d403280a31a461874047802900a22e02026c3a50af2002a011c02302b22f6a025c3eb03b90126002805c808f002c02a83f71db500ce0028089006609441d9874d065a1d2c89f81fb008e004c0248a4f2aea00743448390809300142e0958d0f9d011e002825107661d340fd980f0e96231c366913f1ca60cb435880a7139632fc2c39475014a4a742018005301e0cb45279575072208cc01840338112008c0ac801f17521a9c023801303562cd456a830f10722f8c0d08f6f2351008e0198022808f022400e824e803718c4015801b185e0ce41ce4033868605640198719063e011c0248c7f11560c4401d4049803e0124318829d13e1011e0028033068605641e98da318fe3f8c023803a8093254c7f188c10076251c53b40338686007c38c80890046172439088810ffa0014762911f257a0e641da83d28047022400e8092801f07044ab400580ae008c39c873d1c060124389824f00964a4c3828005009a3ffc2b280231c061ce439e80490e26093c0259293044a2f240cb8005009a3ffc07d8f0923ca003c383894506ca00ca024d8470e2a019c09f8739000a1cf404e82df00921c4c3888072813b019c900802280cf380c011873b0e7a1ce40cb836680931c5404440338046380c0c887112a09008e0198023000a1ce4a1940338066001439c86eb0a3a01243898f4f1e1222d202bc0050e721b92024c0050e721b9401980c50a3a008c38383070e8e015c04c822b26a6012435f882a80af001439e8739013a0b5c6f087130e221c54055403380ae019c71780031a9e112c22980330a26385a02bce2f1a9e015c0624067800a25d471787050046000c6a7844b00ce015c2b3406781e21c5438883450ac236040c58dfa8067) (ReplayFast.packedGroup 6 0xc2c0068041073e002403b80db01c100c60068041073e08dc1d98031001201dc06d872b003100c63598052805b42ec04e4019801603f40168f7101110036006851100321b4c1cd80771312029c803830d044e063c01880a900b2130200cc1ab001a01240c6839b0cee029c41783fb072d0036006800b015a01da006c003014e00040248041073e01fc0048f6500ca185c0468019035608dc31f8855104e58d400684748033076c01d820907861fdc2418018811b0e7c30b80d507ee18e40ed803b04121f5418f83b30119035631a872d01fa1d7c3f0882307ee03540ed407f80820e7c33a807e809301041cf829900121cac02480a701820004071807700161a6c044852501d2000c5c6800d01cd03a602486b30532010400480770016029c06082850a222f5437140e780160fdc83040e3a48e01fc00140898112076a024c29900ee036c024830b001201041cf80e18e5602e4016800b0ebe42ec411847f003a00ea024c29900120e3c1428041009201dc00580e1000202e46d093470d7611ac462935e81c30a64024807701b6002c0208009050a0e7c2c280c30e5660b40164049808201240018299073e01fe053800101820024395807700fe002c34d875f2212208c06a81db001a0fdc9a040d5801658d4044d4f7007500b601692030139012614c8009050a010403b800b0d3618640248511014e030407040498532002403b800b0c321a6c1c7830101320a1402080b900121cac1cf89bb0d061aec37488c50a3a11247b0800101aa11c40169202808301041db86b30736007c184804929ca260c3754073a17600fa020c04507360edcb8d898911bd006e0f7804100e648dc1cd86b3003e006c30281f080e701040f7932301c601140f4971b0016002446f807324fa0222071c1ef246e010607186b30082042c286851312ca0522020c0410dcd038e0f786b322621baa070cee51375026e9cd8855102a209c22d80a52c6a026a03fc07f0012002c2e49273014e0304539400d801a5f32005c00d0015010e006804280fb003403e40bf801a02fa048c00d0121036600680d8805b003401640cb801a032a031c00d00c5037e006875280cb003403240dd801a295206dc00d128103560068baa81a7003439940d1801a280a067c00d0f81031e00685a6818b0034bb740c3801a561a060c00d2af902e60069562816b00344d140b1801a243a057c00d13e902ae0068960814b003466940a1801a2f2a04fc00d16d502760068c66813700346724093801a2eb2046c00d17ad022e0068b26811300344674087801a2dda041c00d11cd02060068c2280f700345a04079801a2e7a039c00d127501c60068b3880af0034573404f801a2c2a026c00d159500fe0068af2807b003456c4019801a2c5a004c00d191e003400c8d2f041200f400483b3227e019401f8b93000e002c75a8b2c807f0ecc3a681fb227e0cb41cd93c900ee007c882808700ae06e200cc0092cca00f2004c00d007a2fd40048d0f0eb623fc3ec8827003234bc37b800108ea003437b804500160fe46788049114d00660068bf50012343c47f87d90f421d6c550803d041200645c99049013a022c6784019801a00242f9804f0016030401e4009801a2fd43318b09003200345c9805b001a0c7c00587c10012090ca8a86f52b8a1f5c42985f50c8100f6006803d009a34ba01ec00d1892082401e8d0f2e464ed43e980010fee179c447403d801a280c01f803d001a08242db82a9013a016c3ad403f801a31241908a03001600fc5c9804d16120022026c00d009a312201fc00d189200fc697804d8cc6003437b80010566343a01fc00d001617cc00c804e807b00645c94033801a001c3e040138d823b1405e400d815e022404d824f001a004a00ac97d010a0392006c5c900660e7401f400b80e20134006812f1916080c00a82151522002c01e9535010607343968d73034e0004ba3813e807b0054694804d001a04bc6458203007a2e3c00e808080170054026800d025e322c622800b11060db4000401580e20134006812f1916080c37b8015000229e439685b101063112038c04d06e200340978c8b040601c41cf92671a52085454880791b7a027404f4071809a00345f7912d0fa61fdc6458203078501360388b3b009a010c6758d290b6a322c0398d330e56007477f8b8f177602744908d6c80e701c40268d290086322c00e92bd237223e41cf80010e5a53da026cd0900e2010c039807b128224bc2f380390b96013203dcd0900e604dc64580711a5208240218ceb0b6a4bc4a5081a7188a007c2e585e7237244f47da4073826e010c67580711a5216d46458b8f11f254d404640718086198c37b8001012631146848525026e33ac2d7872d00e22454699894100f657fc039407191f229546024043940e19940388042813f00745c740718b86064c0024043991634a4ac180010e5a2cec0218d09026e02745c786b900e20e6c2928a07003e5974be78f45075e32fc46f8d330dce1b1c03281270c3a48845f7409d807a566cad040439676000439695831916172400e92df171e010c09582d880e300046228b3b00164ed4038409385663422041d2032a6a0e7c0e681d3034e566c9e58b8e80e30f5468440439a522e3c47c85c919162cecac8803d8e6a0adca38879d0f4244243fd834105620f1a00acab7025e))) (q (ReplayFast.packedGroup 5 0x603c72983b3017611cc9ce81fb01ca03fc017818f098a041419683650ac20e142338aa4801f0ecc00f8473273a07ec003801705425144962800e803f3d14b2e800d0052142c65f88a300621acc03b801f0f563f7c37281010d7660440338285046e1c9c0048bb5001500c63938030801f06e48508125001d00c60068029197e002401a80b9005b002c06e94c68053003404b809501923b14c078027042e1c9c0048083015e02ac058872b0d3e0c7c2db912304124d5c76a40279d8a01dc1cd898880331c9c00c400fa20e003a012c243232e1f5c3e8885d230e0c84141401b81a6026a00cc017060a0064358802506d6005c03280cb001a400403e806f1f82006c081874c804b009400c86b10025009600b806500121874012805b001603740679257004d009600b80650c3a003407e802500ae023c0264025802e0194012807b00e2097c38d80df0052571c0894029810e0acc2f38000804b1a7c01280790572024a012c01700ca078401a800a8033005c0328019009e02841c380170609006600c80a300a200d200cc00b0d42009400c8241001a015c01e803f01b24aba012c00b0d42005c032944f001600a484280248053002c350801700ca185c31e8853001a022c02b85b520b1009e013919700ad009e7c98025a32e01e200bc6c70052604c00b86b30dc9006600680b8802f0064013801704aa025404c8029055e1c9c04140198032432405f40198052009489f839f0d8e00342fc88c516ce1c9c06e800906e60dac395806b06a25cec75c801880531c9c1858025227e0e7c006802908c63b1405a80090e561a7485d80aa805300a489f93a1127a404c17d897f1c6d00a636396b30052276c001830b004a44fc1cf800d00021cb401886990d4e1acc393800901ba030c0058619044200b2018c029227e4e8449e938080530094363800d0192035c29086e31d8a003401284630d661abc393800900160314a634025a27e00a417d80250d6201b49d0800d0e4e00c418c8039139603f404890630086262465f80e509d60ab42608a73001100c6358913f00520bec36380b280531ac436386e4804b1ac43638095017900361f186630e4e0114005800d004a027c12188390e4e1bdc05280090d3611bc00040258bba1bdc393825d001a0004933839f0036010404081ad00ea0e0c052400d90721c9c37b8001001211c43938009008a002c01b91c3001a1aec0f5400d8012000c31a86f72386198c00086bb001a0f8c063820d0486027a006c0032cc21bdc00086630bba499c31a86b300720034014833f08aa031c20d8786801b009400680310d660ecc029403187361acc024803105ae) (q (ReplayFast.packedGroup 4 0x2c00180250d36005c03286010099000e003800f0032004c13680070d661bac27a800f0032005400588a3001200140008e53001a01a428580030022006a00ac00f003d004e01c934e800f003c00c80070e4e0054006801301fa228c0168008802b003c00c83190072262413e401391460074393800b000a003400480dd0182531a002c00f003200142e0890100265acc00a8319073a008a00fc007003100560078019000a240400980cd1ca601a4962800f00320014b598901002603343d285c10bd61d1c4f5889b028a434a002c5e7001e006400286b10d4e1cfc3a68e411cb613a402540138bd6394c00a4005801e0064003801f0042003c00996b3007214cc36f8005008e5392010c01f001e0064009801704ae5acc1368ecd0a661aec36f80b70202041c127805d0e4e0abc026401f8bce003c00c85eb0dd63b34160801f000e0c2c009800d01fa394c3a683bb0cb200841a88727004d008612790c900c603740104027801e0064003824f0e9a0e7c00680d10066018c6ce8072803f1bac00780191d9a0c642f5897d010a237a007c00f004e007c35986e30d9a1bac7a288de801f00d4127800f0e4e03741b58fe8801f007c23980171ca6001c1d9832d273a1d2c0fd80610e821d0c918800f005600a4727877d00aa16641c84029803e) (ReplayFast.packedGroup 1 0x1c9c00280010e5a003c00b800d00ca00540058003000e017c03d85ab030d001e4518009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36355 : (runProg 6 (evenMask 217) (s36355,get4 s36355 0) p36355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h52 h64 h78 h84 h90 h96 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36355 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3623,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u14 Z762 14),Z4680,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1741,(R Z5515 u96 96),Z1741,Z1741⟩,⟨(R Z2478 u64 64),(R (R Z6554 u28 28) u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3864,(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z188 u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),Z4841,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1905,(R Z5633 u96 96),Z1905,Z1905⟩,⟨Z2743,(R Z6843 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z364 71),Z4344,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5136 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),Z5770,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7043 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z569 u28 28),Z4496,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1474,Z5290,Z1474,Z1474⟩,⟨(R Z2264 u43 43),Z6142,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3388,Z7335,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R (R (R Z7683 u52 52) u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R Z4755 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z5537,Z1762,Z1762⟩,⟨(R u121 Z2535 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z3996,Z270,Z270⟩,⟨Z1072,Z4864,Z1072,Z1072⟩,⟨Z1937,Z5665,Z1937,Z1937⟩,⟨(R u62 Z2789 62),(R (R Z6872 u52 52) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4384,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5172 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2078,Z5830,Z2078,Z2078⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7116 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4547,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1554,(R Z5431 u96 96),Z1554,Z1554⟩,⟨(R Z2344 u125 125),(R Z6218 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,(R (R Z7381 u52 52) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R Z7743 u28 28),(R u1 Z42 1)⟩,⟨(R u26 Z879 26),Z4777,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1819,Z5570,Z1819,Z1819⟩,⟨(R Z2585 u58 58),Z6731,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4162 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1104,(R Z5062 u84 84),Z1104,Z1104⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6921,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4428 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5233,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,Z5982,Z2149,Z2149⟩,⟨(R u126 Z3208 126),Z7181,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u14 Z653 14),Z4576,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6318,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z7782,(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z4816,Z932,Z932⟩,⟨(R Z1866 u108 108),(R Z5602 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2637 u52 52),(R Z6783 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4239,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5105 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2920 120),Z6985,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4464 u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1391 u123 123),Z5256,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2233 107),Z6078,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,(R (R Z7290 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),Z4650,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2435 127),(R (R Z6394 u52 52) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3575,Z7515,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R (R Z7616 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u14 Z774 14),Z4695,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨Z2495,(R Z6586 u108 108),Z2495,Z2495⟩⟩,⟨⟨(R Z192 u84 84),Z3874,(R (R (R Z7838 u52 52) u108 108) u116 116),(R Z192 u84 84)⟩,⟨Z1032,Z4845,Z1032,Z1032⟩,⟨Z1919,(R Z5639 u96 96),Z1919,Z1919⟩,⟨Z2758,Z6848,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),Z4354,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5144 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z5777,Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z7059,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,Z4515,Z574,Z574⟩,⟨Z1481,Z5296,Z1481,Z1481⟩,⟨Z2310,Z6158,Z2310,Z2310⟩,⟨Z3427,(R (R Z7341 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R (R Z7703 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4760 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5545,Z1768,Z1768⟩,⟨(R u121 Z2544 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z4012,Z292,Z292⟩,⟨Z1076,Z4879,Z1076,Z1076⟩,⟨Z1948,Z5670,Z1948,Z1948⟩,⟨(R u126 Z2803 126),(R (R Z6881 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,Z4399,Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z5181 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2105 u43 43),Z5841,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z602 14),Z4561,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1559,(R Z5437 u96 96),Z1559,Z1559⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨Z3491,(R (R (R Z7393 u52 52) u108 108) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7754 u28 28),(R u65 Z63 65)⟩,⟨Z897,Z4801,Z897,Z897⟩,⟨Z1825,Z5582,Z1825,Z1825⟩,⟨Z2605,(R (R Z6746 u52 52) u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1110,(R Z5067 u84 84),Z1110,Z1110⟩,⟨Z1976,Z5709,Z1976,Z1976⟩,⟨(R u120 Z2857 120),Z6926,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z496,(R Z4432 u96 96),Z496,Z496⟩,⟨(R Z1364 u28 28),(R Z5240 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2161 u58 58),Z6006,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7198 u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4584,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1659,Z5460,Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6338,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,(R Z7470 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,Z7798,(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4821,Z954,Z954⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5609 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2658,(R (R Z6791 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4316,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5115 u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5739,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6995 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z540,Z4473,Z540,Z540⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5264,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z6094 u52 52) u116 116),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4656,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5492,Z1706,Z1706⟩,⟨(R u107 Z2440 107),(R (R Z6442 u52 52) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3595,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,Z7636,(R u1 Z17 1)⟩,⟨Z802,Z4703,Z802,Z802⟩,⟨Z1754,Z5526,Z1754,Z1754⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6622 u52 52) u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R (R Z7848 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z4852,Z1051,Z1051⟩,⟨Z1923,Z5653,Z1923,Z1923⟩,⟨(R Z2767 u125 125),Z6856,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4370 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,(R Z5151 u84 84),Z1196,Z1196⟩,⟨(R u120 Z2068 120),Z5817,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z580,Z4527,Z580,Z580⟩,⟨(R Z1495 u125 125),Z5305,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2320,Z6174,Z2320,Z2320⟩,⟨Z3437,(R Z7357 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z7721 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4764 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),Z5559,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2551 121),(R (R (R Z6695 u52 52) u108 108) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4042,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1088,Z4885,Z1088,Z1088⟩,⟨Z1952,Z5683,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6893,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4404,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u121 Z1277 121),Z5212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),(R (R Z7150 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z638,Z4565,Z638,Z638⟩,⟨Z1591,Z5444,Z1591,Z1591⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6278 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3503,(R (R Z7421 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4806,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z5591 u96 96),Z1833,Z1833⟩,⟨Z2611,Z6757,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z4196,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5092 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z5713,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2862 127),Z6937,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4446 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1372,(R Z5245 u96 96),Z1372,Z1372⟩,⟨(R Z2183 u108 108),Z6030,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7251 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4630,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2425 u63 63),(R Z6362 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3563,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z159,Z3837,(R (R Z7806 u52 52) u116 116),Z159⟩,⟨(R Z966 u84 84),(R Z4827 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5613 u96 96),Z1879,Z1879⟩,⟨(R (R Z2664 u116 116) u123 123),Z6811,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4325,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5121 u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5748,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7003,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,Z4484,Z550,Z550⟩,⟨(R (R Z1445 u84 84) u96 96),Z5271,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2255,Z6110,Z2255,Z2255⟩,⟨Z3372,Z7313,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),Z4666,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,Z5499,Z1720,Z1720⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6486 u52 52) u116 116),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3611,(R (R Z7559 u52 52) u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7668,(R u65 Z21 65)⟩,⟨(R Z809 u96 96),Z4716,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1758,Z5532,Z1758,Z1758⟩,⟨(R u57 Z2512 57),(R (R Z6646 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3947,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z4860,Z1058,Z1058⟩,⟨Z1930,Z5658,Z1930,Z1930⟩,⟨Z2772,Z6863,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z415 65),Z4377,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R Z5165 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2073 120),Z5823,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),(R Z7085 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z589,Z4536,Z589,Z589⟩,⟨(R Z1499 u125 125),Z5421,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,(R Z6194 u28 28),Z2334,Z2334⟩,⟨Z3451,(R (R Z7375 u52 52) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z7735 u28 28),(R u1 Z38 1)⟩,⟨(R u26 Z866 26),Z4772,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1802 107),Z5564,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2579,Z6715,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4138 u84 84) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1098 u30 30),Z4896,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,Z5689,Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z6901,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z470,Z4415,Z470,Z470⟩,⟨(R u26 Z1296 26),Z5220,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R (R Z7165 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4570,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u127 Z1597 127),Z5449,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 Z2365 62),Z6302,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3512,(R Z7446 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7776,(R u65 Z71 65)⟩,⟨Z917,Z4811,Z917,Z917⟩,⟨Z1848,(R Z5596 u96 96),Z1848,Z1848⟩,⟨Z2632,Z6766,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z4226,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R Z5100 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z5727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),(R (R Z6957 u52 52) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z522,(R Z4452 u96 96),Z522,Z522⟩,⟨Z1381,Z5251,Z1381,Z1381⟩,⟨(R Z2188 u108 108),Z6046,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),Z4641,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5481,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2430 127),Z6378,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,Z3860,(R (R Z7815 u52 52) u116 116),Z164⟩,⟨Z971,(R Z4834 u96 96),Z971,Z971⟩,⟨Z1899,(R Z5627 u96 96),Z1899,Z1899⟩,⟨Z2729,Z6832,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z344 7),Z4330,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5130 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z5764,Z2041,Z2041⟩,⟨(R u57 Z2944 57),(R (R Z7025 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨Z1464,Z5285,Z1464,Z1464⟩,⟨Z2259,Z6122,Z2259,Z2259⟩,⟨Z3382,Z7325,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),Z4675,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5510 u96 96),Z1729,Z1729⟩,⟨Z2463,(R Z6538 u28 28),Z2463,Z2463⟩,⟨Z3616,(R Z7578 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R Z7601 u108 108),(R u1 Z5 1)⟩,⟨(R u14 Z770 14),Z4686,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1743,(R Z5516 u96 96),Z1743,Z1743⟩,⟨(R Z2480 u64 64),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z189,Z3866,(R (R Z7830 u52 52) u116 116),Z189⟩,⟨(R (R Z996 u28 28) u52 52),Z4842,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1908,(R Z5634 u96 96),Z1908,Z1908⟩,⟨Z2744,(R (R Z6844 u28 28) u108 108),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z365 71),Z4348,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5138 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2056 u56 56),Z5772,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2951 121),(R Z7049 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4498,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1475,Z5292,Z1475,Z1475⟩,⟨(R Z2267 u43 43),Z6146,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3422,Z7336,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7691 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4756 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u121 Z2538 121),Z6670,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,⟨Z1073,Z4866,Z1073,Z1073⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨(R u62 Z2790 62),(R Z6874 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5173 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7126 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),Z4548,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1555,(R Z5432 u96 96),Z1555,Z1555⟩,⟨(R Z2345 u125 125),(R (R Z6226 u52 52) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,Z7383,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u26 Z882 26),Z4778,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1820,Z5573,Z1820,Z1820⟩,⟨(R (R Z2586 u52 52) u58 58),Z6733,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4166 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5063 u84 84),Z1105,Z1105⟩,⟨Z1973,Z5698,Z1973,Z1973⟩,⟨(R u120 Z2854 120),(R Z6922 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4429 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1341,(R Z5235 u96 96),Z1341,Z1341⟩,⟨Z2151,(R Z5990 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z7182,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z654 14),Z4581,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z6326,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3527,(R (R Z7459 u52 52) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R (R Z7785 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z4818,Z938,Z938⟩,⟨(R Z1867 u116 116),(R Z5603 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2651,Z6786,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z4240,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5107 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z6990 u52 52) u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z531,Z4469,Z531,Z531⟩,⟨(R Z1392 u123 123),Z5258,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6082,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4652,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2437 127),Z6398,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3589,(R (R Z7520 u52 52) u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R (R Z7625 u52 52) u116 116),(R u1 Z14 1)⟩,⟨Z777,Z4696,Z777,Z777⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z6594 u52 52) u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z194,Z3875,(R (R Z7840 u52 52) u116 116),Z194⟩,⟨Z1041,Z4847,Z1041,Z1041⟩,⟨Z1920,(R Z5641 u96 96),Z1920,Z1920⟩,⟨Z2761,Z6849,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),Z4355,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5146 u84 84),Z1182,Z1182⟩,⟨(R u120 Z2062 120),Z5779,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2962 121),(R Z7064 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,Z4516,Z575,Z575⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨Z2316,(R (R Z6162 u52 52) u116 116),Z2316,Z2316⟩,⟨Z3428,Z7347,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z7712,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4761 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5546,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2547 121),Z6686,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4022,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1077,Z4881,Z1077,Z1077⟩,⟨Z1949,Z5680,Z1949,Z1949⟩,⟨(R u126 Z2806 126),(R (R Z6883 u52 52) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,Z4400,Z440,Z440⟩,⟨(R u57 Z1254 57),(R Z5185 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5843,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7143 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u14 Z603 14),Z4562,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1578 u63 63),(R Z5439 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2351 62),(R Z6254 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,(R Z7401 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z909,Z4802,Z909,Z909⟩,⟨Z1827,(R Z5587 u96 96),Z1827,Z1827⟩,⟨(R Z2607 u116 116),Z6749,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4174 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1113,(R Z5071 u84 84),Z1113,Z1113⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨(R u120 Z2858 120),(R Z6928 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z499,(R Z4440 u96 96),Z499,Z499⟩,⟨(R Z1365 u28 28),(R Z5241 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2162 u58 58),Z6010,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z7200 u52 52) u116 116),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4624,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2396 u78 78),(R (R Z6342 u52 52) u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3545,(R (R Z7472 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R Z7799 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4822,Z958,Z958⟩,⟨Z1871,(R Z5610 u96 96),Z1871,Z1871⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6796 u28 28),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4318 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5116 u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6996 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z546,Z4474,Z546,Z546⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5266,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6098,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),Z4658,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R u127 Z2441 127),Z6462,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3596,(R (R Z7544 u52 52) u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R Z7641 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4704,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1755,Z5527,Z1755,Z1755⟩,⟨(R (R Z2506 u108 108) u128 128),Z6626,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R (R (R Z7849 u52 52) u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4853,Z1053,Z1053⟩,⟨Z1924,Z5655,Z1924,Z1924⟩,⟨(R Z2769 u125 125),Z6858,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4372 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1199,(R Z5152 u84 84),Z1199,Z1199⟩,⟨(R u120 Z2070 120),Z5818,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7073,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z583,Z4528,Z583,Z583⟩,⟨(R Z1496 u125 125),Z5308,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,Z6178,Z2323,Z2323⟩,⟨Z3441,(R (R Z7358 u28 28) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R (R Z7725 u52 52) u116 116),Z35⟩,⟨(R u65 Z856 65),(R Z4766 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z5560,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2556,(R Z6698 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R Z298 u78 78),Z4044,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1089,Z4887,Z1089,Z1089⟩,⟨Z1954,Z5685,Z1954,Z1954⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6895,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4407,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1279 121),Z5215,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5858,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3182 62),(R (R Z7156 u52 52) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z641,Z4566,Z641,Z641⟩,⟨(R u127 Z1592 127),Z5446,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 Z2360 62),(R (R Z6286 u52 52) u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,(R (R Z7442 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4807,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,(R Z5592 u96 96),Z1836,Z1836⟩,⟨(R Z2612 u116 116),Z6759,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4204 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R Z5095 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z6939,Z2863,Z2863⟩⟩,⟨⟨(R Z518 u43 43),(R Z4448 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1373,Z5247,Z1373,Z1373⟩,⟨(R Z2185 u108 108),Z6034,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R (R Z7253 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4631,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u1 Z1674 1),Z5468,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6366,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3564,(R (R Z7486 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R Z7808 u108 108),Z161⟩,⟨(R Z967 u84 84),(R Z4828 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5615 u96 96),Z1885,Z1885⟩,⟨(R Z2665 u123 123),(R (R Z6816 u52 52) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z4327,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R (R Z5125 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7004,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,Z4486,Z551,Z551⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5272,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2256,Z6111,Z2256,Z2256⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),Z4667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨Z2454,(R (R Z6526 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3613,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R (R Z7671 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4751 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1759,Z5534,Z1759,Z1759⟩,⟨(R u57 Z2515 57),Z6654,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z4861,Z1060,Z1060⟩,⟨Z1931,Z5659,Z1931,Z1931⟩,⟨(R u62 Z2777 62),Z6864,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4378,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5166 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2074,Z5824,Z2074,Z2074⟩,⟨(R u57 Z3033 57),(R (R Z7093 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z593,Z4539,Z593,Z593⟩,⟨(R u126 Z1535 126),Z5424,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,Z6202,Z2336,Z2336⟩,⟨Z3452,Z7377,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u26 Z873 26),Z4773,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1805 107),Z5566,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6716,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1101 u30 30),Z4899,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1965,Z5691,Z1965,Z1965⟩,⟨Z2825,Z6910,Z2825,Z2825⟩⟩,⟨⟨Z481,Z4416,Z481,Z481⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5225,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4571,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u127 Z1598 127),Z5450,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6310 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3515,(R Z7447 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z7777,Z88⟩,⟨Z919,(R Z4813 u96 96),Z919,Z919⟩,⟨Z1851,(R Z5598 u96 96),Z1851,Z1851⟩,⟨Z2633,Z6767,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z328 71),Z4230,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R (R Z5102 u84 84) u96 96),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z5728,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2869 127),Z6964,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4456 u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨(R u107 Z2226 107),(R Z6062 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R (R Z7276 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),Z4642,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5482,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2432 107),Z6382,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R (R Z7499 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z165,Z3861,(R (R Z7821 u52 52) u116 116),Z165⟩,⟨Z973,(R Z4836 u96 96),Z973,Z973⟩,⟨Z1900,(R Z5628 u96 96),Z1900,Z1900⟩,⟨Z2735,(R (R Z6837 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),Z4332,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5131 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2045,Z5766,Z2045,Z2045⟩,⟨(R u57 Z2945 57),(R (R Z7029 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z559,Z4491,Z559,Z559⟩,⟨(R Z1469 u30 30),Z5286,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨Z3384,Z7326,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),Z4676,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5511 u96 96),Z1734,Z1734⟩,⟨Z2472,(R Z6542 u28 28),Z2472,Z2472⟩,⟨Z3618,Z7581,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R (R Z7603 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u14 Z771 14),Z4687,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1744,(R Z5517 u96 96),Z1744,Z1744⟩,⟨Z2484,Z6574,Z2484,Z2484⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R (R Z7832 u52 52) u116 116),(R Z190 u84 84)⟩,⟨Z1023,Z4843,Z1023,Z1023⟩,⟨Z1911,(R Z5636 u96 96),Z1911,Z1911⟩,⟨Z2745,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z366 71),Z4352,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5141 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,Z5774,Z2058,Z2058⟩,⟨(R u121 Z2952 121),(R (R Z7051 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4506,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1476,Z5293,Z1476,Z1476⟩,⟨Z2295,Z6150,Z2295,Z2295⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4757 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5543,Z1764,Z1764⟩,⟨(R u121 Z2541 121),(R Z6674 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z286,Z4004,Z286,Z286⟩,⟨Z1074,Z4876,Z1074,Z1074⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R u62 Z2792 62),(R (R Z6876 u52 52) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4394,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5174 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),Z4558,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1556,(R Z5433 u96 96),Z1556,Z1556⟩,⟨(R Z2346 u125 125),Z6234,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,(R Z7384 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R Z7749 u28 28),(R u1 Z45 1)⟩,⟨(R u26 Z884 26),Z4782,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨Z2593,(R Z6738 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u7 Z316 7),(R Z4170 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1107,(R Z5065 u84 84),Z1107,Z1107⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨(R u120 Z2855 120),Z6923,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4430 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1358,(R Z5237 u96 96),Z1358,Z1358⟩,⟨(R Z2157 u58 58),Z5994,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7186 u52 52) u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4582,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5458,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z6330,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,(R (R Z7466 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,(R (R Z7789 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4819,Z940,Z940⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5604 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2652,Z6788,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),Z4247,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5108 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5736,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6992 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),Z4471,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1393 u123 123),Z5261,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6086 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3341,(R Z7297 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2438 107),(R Z6410 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3591,(R Z7526 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R (R Z7628 u52 52) u108 108) u116 116),(R u1 Z15 1)⟩,⟨Z783,Z4701,Z783,Z783⟩,⟨Z1752,Z5524,Z1752,Z1752⟩,⟨(R (R Z2503 u108 108) u128 128),Z6602,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R (R (R Z7844 u52 52) u108 108) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z4849,Z1044,Z1044⟩,⟨Z1921,(R Z5645 u96 96),Z1921,Z1921⟩,⟨Z2764,(R Z6852 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),Z4356,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1187,(R Z5149 u84 84),Z1187,Z1187⟩,⟨(R u120 Z2064 120),Z5781,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2963 121),(R (R Z7066 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,Z4524,Z577,Z577⟩,⟨Z1485,Z5299,Z1485,Z1485⟩,⟨Z2318,(R (R Z6163 u52 52) u116 116),Z2318,Z2318⟩,⟨Z3430,(R Z7353 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z7713,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4762 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5547,Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R Z6690 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4024,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1079,Z4883,Z1079,Z1079⟩,⟨Z1950,Z5681,Z1950,Z1950⟩,⟨(R u126 Z2807 126),(R Z6891 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4402,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u121 Z1274 121),(R Z5188 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z5845,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7146,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z609 14),Z4563,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1579 u63 63),(R Z5441 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2354 62),Z6266,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,(R (R Z7409 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4803,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,(R Z5588 u96 96),Z1829,Z1829⟩,⟨(R Z2608 u116 116),(R Z6754 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R Z5089 u84 84) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5711,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R (R Z6930 u52 52) u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z514,(R Z4442 u96 96),Z514,Z514⟩,⟨Z1369,(R Z5242 u96 96),Z1369,Z1369⟩,⟨Z2171,(R Z6014 u108 108),Z2171,Z2171⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z7236 u52 52) u116 116),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4626,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6346,Z2401,Z2401⟩,⟨Z3546,(R Z7479 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z7800,Z141⟩,⟨Z961,Z4824,Z961,Z961⟩,⟨Z1874,(R Z5611 u96 96),Z1874,Z1874⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z6804 u52 52) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4320 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5117 u84 84) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z547,Z4476,Z547,Z547⟩,⟨(R (R Z1443 u90 90) u96 96),Z5269,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2253,Z6102,Z2253,Z2253⟩,⟨Z3357,(R Z7303 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),Z4659,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1715,Z5495,Z1715,Z1715⟩,⟨(R u127 Z2443 127),Z6466,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3609,Z7547,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4714,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1756,Z5528,Z1756,Z1756⟩,⟨Z2507,Z6630,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R (R (R Z7851 u52 52) u108 108) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z4855,Z1054,Z1054⟩,⟨Z1925,Z5656,Z1925,Z1925⟩,⟨(R Z2770 u125 125),(R Z6859 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4374,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R Z5153 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2071,Z5819,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7078 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z584,Z4532,Z584,Z584⟩,⟨(R Z1497 u125 125),(R Z5418 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,Z6182,Z2325,Z2325⟩,⟨Z3445,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R (R (R Z7728 u52 52) u108 108) u116 116),(R u1 Z36 1)⟩,⟨Z859,Z4770,Z859,Z859⟩,⟨(R u107 Z1796 107),Z5561,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2560,(R (R Z6710 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),(R Z4124 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1092,Z4890,Z1092,Z1092⟩,⟨Z1957,Z5687,Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z6896,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4408,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u121 Z1280 121),Z5216,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5864,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),Z7158,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z644,Z4567,Z644,Z644⟩,⟨(R u127 Z1594 127),Z5447,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 Z2362 62),Z6294,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3506,(R Z7444 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,Z7769,(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4808,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1844 u52 52),(R Z5593 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2613,(R Z6760 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z4206,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R Z5096 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R (R Z6944 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z519 u43 43),(R Z4450 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1375,Z5248,Z1375,Z1375⟩,⟨(R Z2186 u108 108),Z6038,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨Z1680,Z5469,Z1680,Z1680⟩,⟨(R u107 Z2428 107),Z6370,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,(R (R Z7488 u52 52) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z162,Z3858,(R (R Z7810 u52 52) u116 116),Z162⟩,⟨(R Z968 u84 84),(R Z4831 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,(R Z5625 u96 96),Z1888,Z1888⟩,⟨Z2719,Z6818,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z4328,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5127 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5762,Z2030,Z2030⟩,⟨(R u57 Z2942 57),Z7017,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z553,Z4488,Z553,Z553⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨Z2257,Z6114,Z2257,Z2257⟩,⟨Z3375,Z7320,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4668,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5504,Z1724,Z1724⟩,⟨Z2459,(R (R Z6527 u52 52) u116 116),Z2459,Z2459⟩,⟨Z3614,(R (R Z7564 u52 52) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R (R Z7676 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4753 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5535,Z1760,Z1760⟩,⟨(R u57 Z2518 57),(R Z6658 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,(R Z3980 u84 84),Z247,Z247⟩,⟨Z1067,Z4862,Z1067,Z1067⟩,⟨Z1933,Z5661,Z1933,Z1933⟩,⟨(R u62 Z2780 62),(R Z6865 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4380,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5168 u84 84),Z1235,Z1235⟩,⟨(R u120 Z2075 120),Z5826,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z594 u108 108),Z4540,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5425,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2339,Z6206,Z2339,Z2339⟩,⟨Z3454,Z7378,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R Z7741 u28 28),(R u1 Z40 1)⟩,⟨(R u26 Z875 26),Z4774,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1814,Z5567,Z1814,Z1814⟩,⟨(R (R Z2582 u52 52) u58 58),Z6724,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4146 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1102 u30 30),(R Z5058 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1968,Z5693,Z1968,Z1968⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z6915 u52 52) u116 116),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4422 u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5227,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2136,Z5970,Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R (R Z7172 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4572,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1600 u96 96),Z5452,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6311 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3517,(R (R Z7449 u28 28) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R Z7778 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4814,Z924,Z924⟩,⟨Z1857,(R Z5600 u96 96),Z1857,Z1857⟩,⟨(R Z2634 u52 52),(R Z6769 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R Z5103 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2908 120),Z6976,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z525,(R Z4462 u96 96),Z525,Z525⟩,⟨(R Z1389 u123 123),Z5253,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u107 Z2228 107),Z6070,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R (R Z7285 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5483,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6386 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3572,(R (R Z7510 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z178,Z3862,(R Z7823 u108 108),Z178⟩,⟨Z976,Z4838,Z976,Z976⟩,⟨Z1902,(R Z5630 u96 96),Z1902,Z1902⟩,⟨Z2740,(R Z6840 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z362 71),Z4340,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5133 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R (R (R Z7032 u52 52) u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z561,Z4492,Z561,Z561⟩,⟨(R Z1470 u30 30),Z5287,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2261,Z6134,Z2261,Z2261⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),Z4678,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z5513 u96 96),Z1735,Z1735⟩,⟨(R Z2475 u64 64),(R Z6546 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3619,(R (R Z7586 u52 52) u116 116),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7613,(R u1 Z12 1)⟩,⟨(R u14 Z773 14),Z4688,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1746,(R Z5519 u96 96),Z1746,Z1746⟩,⟨Z2489,Z6582,Z2489,Z2489⟩⟩,⟨⟨(R Z191 u84 84),Z3873,(R (R Z7835 u52 52) u116 116),(R Z191 u84 84)⟩,⟨Z1030,Z4844,Z1030,Z1030⟩,⟨Z1914,(R Z5638 u96 96),Z1914,Z1914⟩,⟨Z2757,(R Z6847 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z367 71),Z4353,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5142 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2059 120),Z5775,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2953 121),(R Z7058 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z573,Z4508,Z573,Z573⟩,⟨Z1479,Z5294,Z1479,Z1479⟩,⟨Z2306,(R Z6154 u108 108),Z2306,Z2306⟩,⟨Z3425,Z7338,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7698,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4758 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z6678,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z4010,Z289,Z289⟩,⟨Z1075,Z4877,Z1075,Z1075⟩,⟨Z1945,Z5668,Z1945,Z1945⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5176 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5839,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R (R Z7133 u28 28) u108 108),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨Z1558,(R Z5436 u96 96),Z1558,Z1558⟩,⟨(R Z2347 u125 125),Z6238,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R (R Z7390 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z887,Z4799,Z887,Z887⟩,⟨Z1823,Z5579,Z1823,Z1823⟩,⟨Z2596,(R Z6744 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨Z1975,Z5703,Z1975,Z1975⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6925,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z493,(R Z4431 u96 96),Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5239 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u58 58),Z6002,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3257 127),(R Z7192 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z659 14),Z4583,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5459,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6334 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,Z7469,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R (R (R Z7792 u52 52) u108 108) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z4820,Z943,Z943⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5606 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2655,(R Z6789 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5113 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5738,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6993 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),Z4472,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6090,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3351,Z7298,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4655,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5490,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6434 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3593,(R Z7528 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R (R Z7630 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z791,Z4702,Z791,Z791⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨(R Z2504 u128 128),Z6610,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R (R Z7846 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4851,Z1046,Z1046⟩,⟨Z1922,(R Z5648 u96 96),Z1922,Z1922⟩,⟨(R Z2766 u125 125),(R (R Z6854 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨Z1193,(R Z5150 u84 84),Z1193,Z1193⟩,⟨Z2067,Z5784,Z2067,Z2067⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7068,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z578,Z4526,Z578,Z578⟩,⟨Z1487,Z5301,Z1487,Z1487⟩,⟨Z2319,Z6166,Z2319,Z2319⟩,⟨Z3433,(R Z7355 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R (R Z7716 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4763 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),Z5549,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2550 121),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z4036,Z296,Z296⟩,⟨Z1082,Z4884,Z1082,Z1082⟩,⟨Z1951,Z5682,Z1951,Z1951⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6892,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4403,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u121 Z1276 121),Z5211,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z5848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7147,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,Z4564,Z625,Z625⟩,⟨Z1590,Z5443,Z1590,Z1590⟩,⟨(R u62 Z2356 62),Z6274,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3501,(R Z7413 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4805,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R Z5590 u96 96),Z1831,Z1831⟩,⟨(R Z2610 u116 116),Z6756,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,(R Z5091 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z5712,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6936 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4444 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1370,(R Z5243 u96 96),Z1370,Z1370⟩,⟨Z2180,(R (R Z6022 u52 52) u116 116),Z2180,Z2180⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7246 u52 52) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4628,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u1 Z1668 1),Z5466,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2423 u43 43),Z6350,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3550,(R (R Z7481 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z156,Z3835,(R (R Z7801 u52 52) u116 116),Z156⟩,⟨(R Z964 u84 84),(R Z4826 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z5612 u96 96),Z1876,Z1876⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6808 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4322,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5120 u84 84) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4482,Z548,Z548⟩,⟨(R (R Z1444 u84 84) u90 90),Z5270,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2254,Z6106,Z2254,Z2254⟩,⟨Z3359,(R (R Z7305 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),Z4660,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1718,Z5497,Z1718,Z1718⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6478 u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3610,(R (R Z7550 u52 52) u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7667,(R u65 Z20 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4715,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1757,Z5530,Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6634,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3918,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z4857,Z1056,Z1056⟩,⟨Z1928,Z5657,Z1928,Z1928⟩,⟨(R Z2771 u125 125),(R (R Z6861 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4376,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),(R Z5155 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2072 120),Z5821,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3020 57),(R (R Z7080 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z586,Z4535,Z586,Z586⟩,⟨(R Z1498 u125 125),Z5420,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,Z6186,Z2332,Z2332⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R Z7732 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z864,(R Z4771 u96 96),Z864,Z864⟩,⟨(R u107 Z1799 107),Z5562,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2570,Z6714,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z304 7),(R Z4134 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1095,Z4892,Z1095,Z1095⟩,⟨Z1959,Z5688,Z1959,Z1959⟩,⟨(R u126 Z2816 126),(R (R Z6899 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4414,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1282 u90 90),Z5218,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5915 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7161 u52 52) u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4568,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u127 Z1595 127),Z5448,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6298,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3509,(R Z7445 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R Z7772 u108 108),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4809,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,(R Z5594 u96 96),Z1845,Z1845⟩,⟨Z2629,Z6764,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),Z4212,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R Z5097 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z5726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2865 127),Z6952,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z520,(R Z4451 u96 96),Z520,Z520⟩,⟨Z1379,Z5250,Z1379,Z1379⟩,⟨Z2187,Z6042,Z2187,Z2187⟩,⟨Z3322,(R (R Z7263 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),Z4635,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z6374,Z2429,Z2429⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z163,Z3859,(R (R (R Z7813 u52 52) u108 108) u116 116),Z163⟩,⟨Z969,(R Z4832 u96 96),Z969,Z969⟩,⟨Z1898,(R Z5626 u96 96),Z1898,Z1898⟩,⟨Z2725,(R Z6829 u28 28),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z343 7),Z4329,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z5128 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,Z5763,Z2032,Z2032⟩,⟨(R u57 Z2943 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z555,Z4489,Z555,Z555⟩,⟨Z1461,Z5275,Z1461,Z1461⟩,⟨Z2258,Z6118,Z2258,Z2258⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),Z4674,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z5509 u96 96),Z1726,Z1726⟩,⟨Z2461,(R Z6534 u28 28),Z2461,Z2461⟩,⟨Z3615,(R (R Z7566 u52 52) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R (R Z7680 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4754 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5536,Z1761,Z1761⟩,⟨(R u57 Z2521 57),Z6662,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u14 Z267 14),Z3992,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1070,Z4863,Z1070,Z1070⟩,⟨Z1934,Z5664,Z1934,Z1934⟩,⟨(R u62 Z2781 62),(R (R Z6867 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4382,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5170 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2076 120),Z5828,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7105 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z595 u108 108),Z4546,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6214,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3455,(R Z7379 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7742 u28 28),(R u1 Z41 1)⟩,⟨Z877,Z4776,Z877,Z877⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6729 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4150 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R (R Z5060 u84 84) u96 96),Z1103,Z1103⟩,⟨Z1971,Z5694,Z1971,Z1971⟩,⟨(R u120 Z2852 120),Z6920,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4424 u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5228,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2140,Z5974,Z2140,Z2140⟩,⟨(R u126 Z3207 126),Z7176,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,Z4575,Z651,Z651⟩,⟨Z1614,Z5454,Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z6314,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R Z7450 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R (R Z7780 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4815,Z926,Z926⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5601 u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2635 u52 52),Z6772,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4235,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5104 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2914 120),(R (R Z6980 u52 52) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4463 u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1390 u123 123),Z5254,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u107 Z2230 107),Z6074,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2434 107),Z6390,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,(R Z7512 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z185,Z3863,(R (R Z7825 u52 52) u116 116),Z185⟩,⟨Z982,Z4839,Z982,Z982⟩,⟨Z1903,(R Z5632 u96 96),Z1903,Z1903⟩,⟨Z2741,(R Z6841 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5134 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),Z5769,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),Z7038,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R Z1472 u30 30),Z5288,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2262,Z6138,Z2262,Z2262⟩,⟨Z3386,(R Z7333 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z758,Z4679,Z758,Z758⟩,⟨Z1740,(R Z5514 u96 96),Z1740,Z1740⟩,⟨(R Z2477 u64 64),(R Z6550 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3620,(R Z7591 u28 28),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36355 ok36355)
