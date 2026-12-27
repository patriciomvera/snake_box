import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s42966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326257) (lf 891794097059708948) (lf 90117)) (node (lf 10805829785) (lf 1117019160754192486) (lf 10805829785) (lf 10805829785)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876069) (lf 134703462613062) (lf 1876069) (lf 1876069))) (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 6494001599448057430048) (lf 79791760533807327459983364)) (node (lf 10920940888539839889416) (lf 954873077803057192) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 981896882577490058) (lf 1144039658134257764) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 8191047997842755108872) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456905) (lf 1116976279532273688) (lf 909820590197129258) (lf 11879456905)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262509764628) (lf 1130507970007253012) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8523800631) (lf 891787499989942280) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893321) (lf 1138794) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 14630600794) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130512369127571492) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 101164465848332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3547567) (lf 6272631657866327261206) (lf 1597573)) (node (lf 12013838499) (lf 123155503644696) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 134706147213416) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 3342703) (lf 747687703466000420) (lf 1400971)) (node (lf 837764100167843978) (lf 1035947767908483112) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097464516) (lf 1103464381204840456) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584176538181550126) (lf 738665111048454152) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 125353654517800) (lf 1071965575314260038) (lf 12013756563)) (node (lf 65425170161687) (lf 1116987273641803820) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005383) (lf 138001058545686) (lf 14967005383) (lf 14967005383)) (node (lf 206716307144808) (lf 828743704692031500) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 6107127827) (lf 1035927979182309430) (lf 6107127827) (lf 6107127827)) (node (lf 105015911309471) (lf 17046683754) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 1130514568285077542) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 6125012668180596998164) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 6125039693076896153626) (lf 4630585349)) (node (lf 1026915284114751620) (lf 9371972893730832941080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 8265123241897275113548) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 5903624711100845686792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647185) (lf 3219847) (lf 891802893152731172) (lf 647185)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 137997836746760) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 828755799051681800) (lf 1007715) (lf 1007715))) (node (node (lf 30238247673875) (lf 1035922481624170540) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968320663) (lf 119859250413626) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950549) (lf 1130500273828397082) (lf 16711950549) (lf 16711950549)) (node (lf 2056381) (lf 6272586616372495335436) (lf 2056381) (lf 2056381))) (node (node (lf 1279072873855795220) (lf 918844284475113544) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 104466222547104) (lf 918834386655871030) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101321423) (lf 1130534359763107882) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 765696604417376282) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 15301640232) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 9150611997831264501844) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030211084331) (lf 7010438362724686807048) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 927828394321723526) (lf 100064618266635) (lf 101166210678822) (lf 927828394321723526)) (node (lf 7449485359) (lf 8264979109117012951084) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1130507969470382092) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 101164197412872) (lf 2056371) (lf 2056371))) (node (node (lf 6715326495144419672198) (lf 14227767307) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957909018) (lf 123158993305676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 1130507970812559392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 720652911562194956) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805829783) (lf 1008922874092453972) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 954865382698156090) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348688) (lf 1130511271360757822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 8191102047635353419796) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 999880488116797460) (lf 286727)) (node (lf 15100813465) (lf 10200875032) (lf 15100813465) (lf 15100813465)) (node (lf 125908377182403) (lf 8412670170690432434248) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 138001997692998) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 684626317392527492) (lf 3359079) (lf 828755800662294560) (lf 684626317392527492)) (node (lf 58826892337187) (lf 109958276907048) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921869) (lf 137998105485324) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 6493974564656153624584) (lf 1941677) (lf 1941677))) (node (node (lf 1543675923) (lf 327691) (lf 7305766433879904206896) (lf 1543675923)) (node (lf 12550856883) (lf 954857686116761644) (lf 12550856883) (lf 12550856883)) (node (lf 14832803989) (lf 1130525562193559572) (lf 14832803989) (lf 14832803989)) (node (lf 2040055) (lf 909801898499457032) (lf 2040055) (lf 2040055))) (node (node (lf 101715094446217) (lf 17046757502) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 126458870415456) (lf 69823216705567) (lf 69823216705567)) (node (lf 761947) (lf 1130525563267301412) (lf 761947) (lf 761947)) (node (lf 3547567) (lf 909804097522712588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3211591) (lf 747680006884605974) (lf 1597575)) (node (lf 15235080355) (lf 136349643374616) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1035937872572366920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 5682227753418909384712) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5167489029) (lf 3424627) (lf 828755800930730020) (lf 5167489029)) (node (lf 26941055131661) (lf 1035951066443415592) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1130491476527284232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452495) (lf 6272640657369000624136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704425491) (lf 136348770959400) (lf 130854232637520) (lf 5704425491)) (node (lf 105015777091763) (lf 109963377180726) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 1130514567211335702) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1040507) (lf 7453151215494289850380) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 918836587893719098) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196298398) (lf 8043618185729653817398) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825498701915) (lf 137999850209318) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 7231817312605183361044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 7231844337501482516506) (lf 2483200005)) (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8486511192379956658252) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 828743704423596040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 3441021) (lf 6494019617145101828134) (lf 647199)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1130534357481406472) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 7453250292487068925960) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632912558071889926) (lf 12214919222) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 136351925076026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950537) (lf 1130512368456482842) (lf 16711950537) (lf 16711950537)) (node (lf 1941725) (lf 7231817308207136849932) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 981894679258415176) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 138000521101360) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 720657311219318804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3244383) (lf 101165405175834) (lf 319495)) (node (lf 126456052375686) (lf 17046683688) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979639883) (lf 9150593986731289870426) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801067) (lf 675614716265152520) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473613) (lf 10201686040) (lf 891803992664358950) (lf 3288473613)) (node (lf 4228243495) (lf 7822320301741961707564) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 1130525561656688652) (lf 1745107) (lf 1745107)) (node (lf 9224480056518695862450) (lf 7453340364479616499720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 14630871130) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 136353133035596) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 1130525562998865952) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555360443678942) (lf 6272640659568023879692) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12819095707) (lf 1008926172627337306) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 981886980462428218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 1130525565012131902) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 7231916391796985692180) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 7010456384819777716246) (lf 286739)) (node (lf 2617548835) (lf 1143997876691861528) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8265123239698251857992) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 138002266128458) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900803498022609030) (lf 3309929) (lf 7305793446681575456800) (lf 900803498022609030)) (node (lf 90067113590792198824411146) (lf 1008918473160097832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 138001460928574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 8191075019440519381000) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 100064886702120) (lf 96764003221552) (lf 5570256915)) (node (lf 12550824083) (lf 8486511174787770613804) (lf 12550824083) (lf 12550824083)) (node (lf 1728711) (lf 1130488178931875862) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 1071931485487693832) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780617) (lf 900819990092513334) (lf 10805780617) (lf 10805780617)) (node (lf 11732696719070564040734) (lf 126459138850916) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6241820749) (lf 1130496976098770982) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 6493929535256949604372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342663) (lf 8191210135125922136086) (lf 1335443)) (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 1144024264971468872) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526567) (lf 6493884492663606050824) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3375481) (lf 7010555471708161441828) (lf 112711552868493)) (node (lf 11068532859376786292772) (lf 1144039658134208552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 1130496974085505032) (lf 5436465223) (lf 5436465223)) (node (lf 15973843120) (lf 7231871349203642138632) (lf 15973843120) (lf 15973843120))) (node (node (lf 117108257235077) (lf 819749699509993516) (lf 891817186803892286) (lf 117108257235077)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745049) (lf 137998776467478) (lf 1745049) (lf 1745049)) (node (lf 2089211) (lf 8781316788803793485836) (lf 2089211) (lf 2089211))) (node (node (lf 981886983751221386) (lf 1008908580441292858) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308705) (lf 7822320307239519846454) (lf 12819308705) (lf 12819308705)) (node (lf 12913153249393756454942) (lf 1130507971483648042) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 693635713455046676) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 6272631660065350516762) (lf 11074084997)) (node (lf 56628540153895) (lf 1144008871808172072) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 9150611993433217990732) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 666607517010395144) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187975) (lf 3359103) (lf 792724799251415078) (lf 1187975)) (node (lf 8707709976289488486564) (lf 6863008545114027376684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 1130485979237498892) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 7305703361494888349704) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 12482723851) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 123158724870216) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 137999044902938) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 6051252709085342334988) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 1117002668079775816) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 7822320309438543102010) (lf 6644359235) (lf 6644359235)) (node (lf 140202699612367) (lf 138001461477438) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 828752501322055700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3375457) (lf 882790194729222170) (lf 1368199)) (node (lf 57727112241189) (lf 981884780365135912) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 1117012562409242714) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 6125012661583527231496) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957257) (lf 918817895927611416) (lf 7305703380186586021930) (lf 5435957257)) (node (lf 26941189365801) (lf 900814490588217388) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 7305793433487435923464) (lf 2040053) (lf 2040053))) (node (node (lf 88520954929301) (lf 15301927012) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150620029098) (lf 125358553464916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 1130494776941264932) (lf 122610245066907) (lf 122610245066907)) (node (lf 9408965512754617893054) (lf 7010528436916257636364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841503) (lf 1144034161448697946) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1144016568390074426) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 101165002719252) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 7010483406417541988374) (lf 1106053)) (node (lf 3422904355) (lf 109961363914776) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167502018) (lf 9150566955237920948296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820014244) (lf 16845176912) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 3457387) (lf 6272640672762163413028) (lf 352267)) (node (lf 102815948431523) (lf 1026937269984591912) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 138003608412254) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 6493992579054663139336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 109960491499560) (lf 107764488208452) (lf 14161191059)) (node (lf 34638307680279) (lf 9150611975841031946284) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826967) (lf 1130493676490096662) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 981884783653765174) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 15435907174) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 101166210834470) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 8191029990041315360788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3195211) (lf 891795196571336726) (lf 1089541)) (node (lf 125905692565667) (lf 9371846792941266337816) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 8486457149184428113996) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 630578719991365640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401546) (lf 3473785) (lf 855774096133701668) (lf 918828891648401546)) (node (lf 97318390292645) (lf 100067101294636) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1130507969201946632) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 8191102041038283653128) (lf 1007735) (lf 1007735))) (node (node (lf 954846693886673028) (lf 900814492802809900) (lf 107759119499332) (lf 954846693886673028)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040009) (lf 1130493676758532122) (lf 2040009) (lf 2040009)) (node (lf 893021) (lf 6493929530858903093260) (lf 893021) (lf 893021))) (node (node (lf 6241394715) (lf 102261695397895) (lf 6241394715) (lf 6241394715)) (node (lf 12685025441) (lf 8486403093894271664182) (lf 12685025441) (lf 12685025441)) (node (lf 15101321435) (lf 138000118448170) (lf 15101321435) (lf 15101321435)) (node (lf 3424537) (lf 6493974571253223391252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 6494019610548032061466) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 13690830888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1144026463994724428) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 6124994647185017716744) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695883) (lf 3539327) (lf 891813892429758502) (lf 1695883)) (node (lf 8707709976289488437388) (lf 8412535047308448284716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 1130493675819008012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 891813890416492552) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 13422911560) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115755) (lf 136352864600136) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 7010483400919983849484) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 112159515033676) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 900822187169611834) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 138003608961118) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 6494001592850987663380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 6272631663363885400096) (lf 40133852274697)) (node (lf 26940786647049) (lf 981886979388424232) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 9371972933313251541088) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 7231817306008113594376) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 1026904286984699928) (lf 7453367404769078444074) (lf 9731940489)) (node (lf 1369121227842846736) (lf 8265060173910305767468) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1744981) (lf 1103472078591655956) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 8781532959386884407304) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929289) (lf 15436177510) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227823600260169882) (lf 139652204838996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 134702523777060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 7305703363693911605260) (lf 3227907) (lf 3227907))) (node (node (lf 6509830169) (lf 1035953267949748324) (lf 6509830169) (lf 6509830169)) (node (lf 55530505150469) (lf 8265060189303468556360) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7305793440084505690132) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 909808493958610964) (lf 155653)) (node (lf 123705863954585) (lf 136348770959466) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907571876035) (lf 9371864833728054919240) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 138001997496390) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 828753601639006240) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 981894675969933352) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1144040757645885542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 693629116385280008) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 1143997877296545816) (lf 882806693846089776) (lf 11879587985)) (node (lf 1450129) (lf 9371864818334892130348) (lf 1450129) (lf 1450129)) (node (lf 14295916741) (lf 1130512368053829652) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 16644104312) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148527) (lf 136354072559706) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321755) (lf 1130514568150859812) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 882782498147827724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3178821) (lf 6493992586751244533782) (lf 1138823)) (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1026930673317609544) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 138004682096744) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 3482023) (lf 747687705076613156) (lf 1663115)) (node (lf 102266058326154) (lf 119853881704488) (lf 102266058326154) (lf 102266058326154)) (node (lf 990904631520952460) (lf 1130485978969063432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 8191093033839028895752) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 126452897726504) (lf 111063023288394) (lf 14161240211)) (node (lf 65424633159703) (lf 1144008871808679980) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161600663) (lf 1130507970141470742) (lf 14161600663) (lf 14161600663)) (node (lf 16712130745) (lf 7010429357724455305228) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 100064887128118) (lf 6107389979) (lf 6107389979)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (node (lf 1008927827197329612) (lf 137999850012710) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211535) (lf 6272586620770541846548) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 6272613645666841002010) (lf 1409392645)) (node (lf 125355399856260) (lf 1143997876692402200) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 981896876067078220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 6051198663690790535176) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385035) (lf 3375485) (lf 90166933454884) (lf 385035)) (node (lf 130303739125901) (lf 119858310889516) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 7010528434717234380808) (lf 1007699) (lf 1007699))) (node (node (lf 30238650343447) (lf 94567328989228) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 123157785346106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239449) (lf 138001058578458) (lf 15101239449) (lf 15101239449)) (node (lf 2007277) (lf 6493947545257412608012) (lf 2007277) (lf 2007277))) (node (node (lf 1279072873855795212) (lf 954873077803057159) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 104465954111648) (lf 8265123229802647207990) (lf 104465954111648) (lf 104465954111648)) (node (lf 17114603743) (lf 1130507971886301232) (lf 17114603743) (lf 17114603743)) (node (lf 3244315) (lf 7453205263087864905748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3490139) (lf 765696606027989018) (lf 1105927)) (node (lf 100066766635142) (lf 15435874344) (lf 100066766635142) (lf 100066766635142)) (node (lf 1663051) (lf 9371972926716181774420) (lf 1663051) (lf 1663051)) (node (lf 59930565173323) (lf 7231799291609604079624) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1187857) (lf 83571943735320) (lf 1071957877524906022) (lf 1187857)) (node (lf 3154468903) (lf 837764095804915756) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 1130512367516958732) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 1071957875511640072) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 14228217940) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 125358016593996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 1130512368859136032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 6272631652368769122316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819112095) (lf 116557561544788) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8265123232001670463546) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348640) (lf 1130512370872401982) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 747678908983590932) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 5903651740395191353366) (lf 155659)) (node (lf 15100813457) (lf 837753097467265048) (lf 15100813457) (lf 15100813457)) (node (lf 125907840344261) (lf 8486457146985404858440) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 1130534361642156102) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7379382255801213173892) (lf 3408231) (lf 792721502327144480) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 1117002666804314152) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 137998776573974) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 828750301493461000) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1138728) (lf 7453376415266868084784) (lf 1812111379)) (node (lf 12282388643) (lf 8265123224305089069100) (lf 12282388643) (lf 12282388643)) (node (lf 14295802005) (lf 134700107366420) (lf 14295802005) (lf 14295802005)) (node (lf 16712130743) (lf 74773770665992) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876937) (lf 17046683659) (lf 10268876937) (lf 10268876937)) (node (lf 69823216672815) (lf 15033253984) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 134701181108260) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 76972793921548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3227975) (lf 8191102048734865047574) (lf 1204363)) (node (lf 12013887651) (lf 139648178307096) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 9150620998433449492552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 5903588682303826657288) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167751181) (lf 3473779) (lf 7010528450110397169700) (lf 5167751181)) (node (lf 24741897609229) (lf 1144037459110920232) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1103472077786349576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139654017630414) (lf 6494001586253917896712) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 5704458261) (lf 139646432772103) (lf 7305793463174249873470) (lf 5704458261)) (node (lf 101717107957927) (lf 112162400469046) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 137998776270870) (lf 1843413) (lf 1843413)) (node (lf 1007723) (lf 666609716033650700) (lf 1007723) (lf 1007723))) (node (node (lf 837756402512576650) (lf 981886982408585274) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819341497) (lf 8264979114614571089974) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701903) (lf 1130534359494672422) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 7305604288900155785236) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 7305631313796454940698) (lf 4630814725)) (node (lf 30239321546787) (lf 981879282806915112) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259986953) (lf 1008918473831350348) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 7231790284410349322248) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 3473789) (lf 828755801064947750) (lf 647215)) (node (lf 103915460010125) (lf 11543593004) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 666609718516678668) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 765686708812726280) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856673923078) (lf 12214255627) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651826838) (lf 112163608428616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101141145) (lf 1130514567479771162) (lf 15101141145) (lf 15101141145)) (node (lf 1941693) (lf 7305604284502109274124) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 1035937874518523976) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1026920777712959542) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1130525564072607792) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 6125057704176870785044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3277151) (lf 101165405372442) (lf 581639)) (node (lf 1035927981061849222) (lf 837769590141796392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 9371954915616207143002) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 8191029983444245594120) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 819738704125280280) (lf 91266445082662) (lf 5435957261)) (node (lf 7449468967) (lf 8043681230626878980140) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 134699570495500) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 855758701360300040) (lf 991349) (lf 991349))) (node (node (lf 18143619751945) (lf 15033491552) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 139651667968076) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 134700912672800) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148555360443678910) (lf 828753600296828940) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14966579355) (lf 119856096428122) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 134702925938750) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195179) (lf 792714905257377812) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 8191048005539336503318) (lf 548883)) (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 8412697192288196706376) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 1130534361910591562) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1138699) (lf 3359083) (lf 891800692518862880) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1026932871938015272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 138001997799494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324327) (lf 720650714149552136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 102258474024967) (lf 104465953325118) (lf 10134659219)) (node (lf 837769598262853778) (lf 1008900881645305900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728663) (lf 1103469879702585366) (lf 1728663) (lf 1728663)) (node (lf 2023655) (lf 5534689831825006821388) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 900819990360948790) (lf 12416458905) (lf 12416458905)) (node (lf 96114251522628260181950494) (lf 15301689444) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761941) (lf 1130500274633703462) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 828744804740546580) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3424585) (lf 7305793441184017317910) (lf 1597587)) (node (lf 55528357437477) (lf 837753100688637976) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893181639) (lf 8043735291414593568844) (lf 13893181639) (lf 13893181639)) (node (lf 127008828350631) (lf 7010393326728413020168) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774698310208405636) (lf 3408249) (lf 7305703376888051138596) (lf 774698310208405636)) (node (lf 11068532859376786292748) (lf 1117019159478976552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376005711) (lf 1130500272620437512) (lf 6376005711) (lf 6376005711)) (node (lf 15973843120) (lf 7305658325498614562824) (lf 15973843120) (lf 15973843120))) (node (node (lf 83572884127876) (lf 837764092583575559) (lf 891820483728162884) (lf 83572884127876)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843401) (lf 1130534358420930582) (lf 1843401) (lf 1843401)) (node (lf 2056411) (lf 5682272791614206427148) (lf 2056411) (lf 2056411))) (node (node (lf 8043618172539877081226) (lf 1026922976333217799) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819243169) (lf 8043681236124437119030) (lf 12819243169) (lf 12819243169)) (node (lf 105785658228184424664121374) (lf 1130511270018580522) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 6051252713483388846100) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 6493992588950267789338) (lf 13221568645)) (node (lf 56628540137507) (lf 12214255656) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874249) (lf 9371972922318135263308) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273269289) (lf 8191020976244990836744) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302673) (lf 3383707) (lf 792724800862027814) (lf 1302673)) (node (lf 8707655931444491223180) (lf 7379517379178834346028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1103466580496564236) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 792708306576998408) (lf 2007219) (lf 2007219))) (node (node (lf 100615985504407) (lf 12483387450) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 125357748158536) (lf 16711622809) (lf 16711622809)) (node (lf 52233044189211) (lf 1130534358689366042) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975227999) (lf 6125039685380314759180) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2080595991) (lf 954875280517398604) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 8043681238323460374586) (lf 5570650179) (lf 5570650179)) (node (lf 140202699612319) (lf 138001998348358) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 7231862348601457147924) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3408225) (lf 891797393983979546) (lf 1630343)) (node (lf 26940786663433) (lf 1144014369366392872) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 1144034160576118874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261412394) (lf 6272586614173472079880) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288604689) (lf 954846692946640920) (lf 792726999885283370) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 9150485875051465343020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1103466581033435156) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 7453367386077380771848) (lf 2007269) (lf 2007269))) (node (node (lf 84122774184073) (lf 15301640203) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 126458065109076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 1103475378200330276) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104918) (lf 123154631311456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 9372062984415078187066) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1130512371275055172) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 855765298430066708) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 7305631311597431685142) (lf 1138821)) (node (lf 6644129827) (lf 112160387203096) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 9371927884122838220872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3506539) (lf 6494001601647080685604) (lf 614411)) (node (lf 837764100167843978) (lf 116555346772008) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849485) (lf 1130480481410842632) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291535) (lf 828752500516749320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 112159514787880) (lf 107764488405060) (lf 10403111059)) (node (lf 30239992635415) (lf 9371972904725949218860) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 1130494776001740822) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583272) (lf 6124985642184786214924) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3959676955) (lf 1008906381418037302) (lf 3959676955) (lf 3959676955)) (node (lf 12819292319) (lf 136354877866086) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 138001058676774) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 675621314945531924) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3244363) (lf 82470352060438) (lf 872488965)) (node (lf 125905692565637) (lf 981868288764755992) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 954875278302806092) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 8190984947447971807240) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828891447050372) (lf 3506553) (lf 7453367401470543560740) (lf 918828891447050372)) (node (lf 97318390292621) (lf 102266124582956) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130511267736879112) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 747672311913824264) (lf 974947) (lf 974947))) (node (node (lf 116558232961156) (lf 918828891312324652) (lf 909835983359918150) (lf 116558232961156)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1646745) (lf 1130494776270176282) (lf 1646745) (lf 1646745)) (node (lf 1711434936395595868) (lf 828744804203675660) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111373) (lf 102263910383674) (lf 1812111373) (lf 1812111373)) (node (lf 12416589985) (lf 900819988146356278) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195727) (lf 1130525563669954602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473689) (lf 828750302298767380) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 828755800259641370) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 14227767336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 8265123246295321624660) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 6272568599774962565128) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302663) (lf 83571943604235) (lf 909828290939273254) (lf 1302663)) (node (lf 3288719403) (lf 819749697295401004) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1130494775330652172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 909828288926007304) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 13690830859) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 139651399532616) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130496975696117792) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 7231844329804901122060) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596055) (lf 1117004867103031372) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8043699252721969889338) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 16443179112) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 6493992592248802672672) (lf 40134926016521)) (node (lf 57727649128485) (lf 1035930175722176552) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 1035951066711900256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 7305604282303086018568) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715085) (lf 1035911486239457304) (lf 7453376411968333201450) (lf 10805715085)) (node (lf 1369121227708629008) (lf 8412634126500250615852) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 46734814781461) (lf 1130493676355878932) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349911) (lf 868359) (lf 101715631349911) (lf 101715631349911)) (node (lf 1548475) (lf 123159932829786) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029609626) (lf 138001058660388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 792710507210866700) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 125353654567012) (lf 6509830161) (lf 6509830161)) (node (lf 97926090784102505085681668) (lf 8412634141893413404744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 134703328591940) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 882786897804951572) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 909808495569223700) (lf 286725)) (node (lf 15100813471) (lf 139647305891946) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 8043735289215570313288) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1130525565549002822) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 79791760605869319544422404) (lf 3506533) (lf 747685504442744864) (lf 79791760605869319544422404)) (node (lf 58827026571307) (lf 1026930672914726952) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1144050653250650218) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 6125039683181291503624) (lf 1941733) (lf 1941733))) (node (node (lf 792721505079361672) (lf 94567328481320) (lf 891813893100847152) (lf 792721505079361672)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1130514567077117972) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 909801896888844296) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715631349909) (lf 16643981323) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869909) (lf 134701180911652) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 891789697402585100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3195205) (lf 738672809240461334) (lf 1204359)) (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 5460866824533992112136) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155085) (lf 3359091) (lf 8781397866791225835556) (lf 1155085)) (node (lf 1417261) (lf 1144034160575987752) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1130488177992351752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 738665112659066888) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 122058139484240) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 9372062976718496792620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 1130511268676403222) (lf 16577716423) (lf 16577716423)) (node (lf 136905708437688) (lf 7231790286609372577804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957989897410068490) (lf 1116992772475125814) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866527) (lf 7379535399074901999670) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 828747003763834900) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 828750302701420570) (lf 2483134469)) (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9371927886321861476428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 6124985639985762959368) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385031) (lf 3391869) (lf 999889284209819684) (lf 385031)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 134699302060040) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7231889363602151653384) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 1116987274916986924) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 125356808634426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711852233) (lf 1130507970409906202) (lf 16711852233) (lf 16711852233)) (node (lf 2007261) (lf 828747003226963980) (lf 2007261) (lf 2007261))) (node (node (lf 1279072873453092876) (lf 954873077803057163) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 103366442483872) (lf 981884781439172662) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321375) (lf 1130512369932877872) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 720657309608706068) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3162463) (lf 855785094605422618) (lf 73735)) (node (lf 126455045701766) (lf 868392) (lf 126455045701766) (lf 126455045701766)) (node (lf 50032947060803) (lf 8412724223781565628506) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930565173291) (lf 7305586267904576503816) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1140957193) (lf 774702707851493400) (lf 7305793449980110340134) (lf 1140957193)) (node (lf 4228243499) (lf 9371783753541599313964) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 1130514566540247052) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 7231979435594699227144) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 14630838362) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 126457528238156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 1130514567882424352) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310257855) (lf 7010501415318493364236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966595743) (lf 1117009265149542484) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323032608) (lf 1130514569895690302) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 6494019607249497178132) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 6272586621870053474326) (lf 286731)) (node (lf 1008894837821472912) (lf 900803493189976088) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377215173) (lf 954873079279550536) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304034852) (lf 138002265931850) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 900799099506311300) (lf 3424615) (lf 855785095008075808) (lf 900799099506311300)) (node (lf 58827831894059) (lf 1144024264971190312) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 137999447662624) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7305631303900850290696) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 100064618266664) (lf 891809488611885104) (lf 1812127763)) (node (lf 12282388627) (lf 981879283881033772) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 137998642249748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 1071931485487497224) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 17046790270) (lf 12416393365) (lf 12416393365)) (node (lf 11732412989545260630046) (lf 136354475212896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 137999715991588) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 5682272796012252938260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3260743) (lf 6494019608349008805910) (lf 1335435)) (node (lf 15235113123) (lf 6863008534118911098904) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 9371981927318366765128) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214755541699262988326) (lf 6051162634893771505672) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 765702103586127908) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 1035953265466703912) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1130493675550572552) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 828753600028393480) (lf 16040960177) (lf 16040960177))) (node (node (lf 5704425477) (lf 139646432772107) (lf 7453376422963449479230) (lf 5704425477)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745097) (lf 1130525562327777302) (lf 1745097) (lf 1745097)) (node (lf 1007707) (lf 8191020978444014092300) (lf 1007707) (lf 1007707))) (node (node (lf 981871590588432522) (lf 981886982677020730) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819341489) (lf 837769593363054646) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701855) (lf 1130500274902138922) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 7453178241490100633620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 7453205266386399789082) (lf 9463472261)) (node (lf 30239724216359) (lf 1026915279751708712) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 8486529206778466173004) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 7305577260705321746440) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 136350985551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8191120055436793167880) (lf 2056437) (lf 2056437))) (node (node (lf 10256632915856606773254) (lf 12214951990) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711753881) (lf 137999044706330) (lf 16711753881) (lf 16711753881)) (node (lf 1810621) (lf 7453178237092054122508) (lf 1810621) (lf 1810621))) (node (node (lf 2214846487) (lf 1035937874786959432) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 138000521297968) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 6272631656766815633428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1071957876719599642) (lf 1122439)) (node (lf 26940786663461) (lf 918834384642424872) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1026940568922259546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 675614717875765256) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 819738704393715736) (lf 1071947978162110502) (lf 2214731785)) (node (lf 7449600047) (lf 8412616112101741101100) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 137998105378828) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 8191210127429340741640) (lf 958565) (lf 958565))) (node (node (lf 1261025489527685140) (lf 15033524320) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 137999447556128) (lf 121510733373595) (lf 121510733373595)) (node (lf 1148555360443547838) (lf 7305658327697637818380) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 9371954898024021098554) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 138001460822078) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 855785094202769428) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 6493974572352735019030) (lf 548899)) (node (lf 3422855203) (lf 100065759117336) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311429) (lf 8486484168583169130568) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 138003608223824) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3391851) (lf 891800694129475616) (lf 106507)) (node (lf 90068884532267570048622602) (lf 1035940071326973992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 138002266234954) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833871) (lf 6125057697579801018376) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 102263909990440) (lf 104465953521726) (lf 10403094675)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1130491477466808342) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 918834388870463542) (lf 12416393353) (lf 12416393353)) (node (lf 12819325111) (lf 136354743648356) (lf 12819325111) (lf 12819325111)) (node (lf 761933) (lf 101166210785318) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3457353) (lf 891795194960723990) (lf 1597603)) (node (lf 10773096719422698307588) (lf 8043681219631762702360) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127007486189767) (lf 8265096220299510841420) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 7305541231908302716936) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918813498284261508) (lf 3424633) (lf 792723701350400036) (lf 918813498284261508)) (node (lf 11068532857727317475340) (lf 1144040757645852712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 1949872) (lf 7453232278088559411208) (lf 1949872) (lf 1949872))) (node (node (lf 954846693886673028) (lf 837764098019508268) (lf 8191246189211708604484) (lf 954846693886673028)) (node (lf 135802102669479) (lf 126456051843126) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040033) (lf 1103469879971020826) (lf 2040033) (lf 2040033)) (node (lf 2056379) (lf 6051207673089068548108) (lf 2056379) (lf 2056379))) (node (node (lf 2214813717) (lf 1026922978950807610) (lf 2214813717) (lf 2214813717)) (node (lf 12685090993) (lf 8265042165009354391606) (lf 12685090993) (lf 12685090993)) (node (lf 12913288357932668928030) (lf 1130512369530224682) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 6125039689778361270292) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 6272640667264605274138) (lf 10000375941)) (node (lf 56628540203047) (lf 12482723880) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077023300) (lf 1035940071595622476) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500738633) (lf 666607518621007880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 3408255) (lf 855785095410728998) (lf 1695889)) (node (lf 8707709976289488486540) (lf 7527091331768779194412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 1130488178260787212) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 792708308187611144) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 13422878792) (lf 10671562903) (lf 10671562903)) (node (lf 136351858475160) (lf 126457259802696) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398212635) (lf 1103472079396962336) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975227967) (lf 6272613637970259607564) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 4228112411) (lf 981896878281670732) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 8412616119798322495546) (lf 6644392003) (lf 6644392003)) (node (lf 17114587343) (lf 138002266783818) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 738671709728833556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3440993) (lf 891797395594592282) (lf 1122313)) (node (lf 57727649128487) (lf 900822184887795752) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813212455107) (lf 8486529217773582450784) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288167125515646877738) (lf 6493947543058389352456) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 981868290710913048) (lf 909828291207708714) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 7822338316140471222316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1130488178797658132) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 882780299124572168) (lf 2007253) (lf 2007253))) (node (node (lf 101715094462613) (lf 15301959780) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 14227947604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1130496975964553252) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 7822338331533634011208) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 134703328395332) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 8191210134026410508308) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 720658409120333846) (lf 1204357)) (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8486511190180933402696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65428391796839) (lf 138003608305758) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1155211) (lf 3285391) (lf 828753601907441700) (lf 1155211)) (node (lf 94569476931722) (lf 1144030862041055272) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793800333) (lf 1103463281693196296) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 7305649318299359805448) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 119856096297000) (lf 108863999836230) (lf 12013723795)) (node (lf 34638307581975) (lf 1035922479409578028) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 1130496975025029142) (lf 1630359) (lf 1630359)) (node (lf 1693419988264583272) (lf 6272559594774731063308) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6107160603) (lf 1026920779927552054) (lf 6107160603) (lf 6107160603)) (node (lf 17114325175) (lf 139653412798566) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1130507971215212582) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 5903651739295679725588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 999881587628425238) (lf 1409359877)) (node (lf 94569074278532) (lf 9371927857734559154200) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 9150539935839179931724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 630578721601978376) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253969) (lf 3539321) (lf 882795693897973796) (lf 253969)) (node (lf 130304007577771) (lf 109962706092076) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931))) (node (node (lf 116558434312324) (lf 954857688331354156) (lf 108858631127110) (lf 116558434312324)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (node (lf 2039961) (lf 765696606900404250) (lf 2039961) (lf 2039961)) (node (lf 2056429) (lf 6051225687487578062860) (lf 2056429) (lf 2056429))) (node (node (lf 2214764557) (lf 1116994971498381370) (lf 2214764557) (lf 2214764557)) (node (lf 104466222612656) (lf 9150485880549023481910) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862875) (lf 134701583761450) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 7010483405318030360596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7010528444612839030810) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 8486484175180238897236) (lf 13490512009) (lf 13490512009)) (node (lf 13282128667113555558440) (lf 6493929528659879837704) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695879) (lf 1105931) (lf 101166210482214) (lf 1695879)) (node (lf 3288719399) (lf 9371765739143089799212) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1130496974353940492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 101164197216264) (lf 2056419) (lf 2056419))) (node (node (lf 12282159251) (lf 13691347020) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 116561923440716) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1130500274231050272) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 7305631306099873546252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 1144026464867303500) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 918836585679126586) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 16845832296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 7010510426915794632724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 738678306798600224) (lf 40134926082057)) (node (lf 57727112224777) (lf 102261695397928) (lf 57727112224777) (lf 57727112224777)) (node (lf 927853687049044106) (lf 9150621013826612281444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 7453178234893030866952) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456909) (lf 83571944275992) (lf 891806190077001770) (lf 11879456909)) (node (lf 11879686289) (lf 8486421102795223040044) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262509879364) (lf 1130494775867523092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147447) (lf 891787498379329544) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780631) (lf 1106026) (lf 10805780631) (lf 10805780631)) (node (lf 12685107373) (lf 125358956118106) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1130507971080994852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675))) (node (node (lf 53328528744465) (lf 1117018061242564708) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681079912863791333380) (lf 8486421118188385828936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 891794095449096212) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 81370840432660) (lf 548869)) (node (lf 10805780625) (lf 1144050654123114616) (lf 10805780625) (lf 10805780625)) (node (lf 125907840311491) (lf 8265096218100487585864) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 134703462809670) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 79791760605869320014209030) (lf 3539301) (lf 747685506053357600) (lf 79791760605869320014209030)) (node (lf 32438613270563) (lf 1035937872303685672) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 137997837049864) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 6272613635771236352008) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 1105960) (lf 101166881767472) (lf 1204243)) (node (lf 3959873587) (lf 8412670155297269645356) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 137998642053140) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 8191264170624869285896) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 16644137080) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 125359358771296) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869901) (lf 137999715794980) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 891789699013197836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3162439) (lf 828753600967917590) (lf 1335431)) (node (lf 12013854883) (lf 10201415704) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 9371972920119112007752) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 5534653800828964536328) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5167521805) (lf 3391859) (lf 6494019616045590200356) (lf 5167521805)) (node (lf 26941055131685) (lf 1026943867054456872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 1103469878763061256) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718415) (lf 8781388844198808289288) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 9329000488) (lf 12348883024) (lf 1220629)) (node (lf 11437512784544503578646) (lf 102266795671606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 1130512368188047382) (lf 14966907031) (lf 14966907031)) (node (lf 2056315) (lf 7305577262904345001996) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 900822189384204346) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 7527109351664846848054) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034767) (lf 134701315325990) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 7010456383720266088468) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 125355869642884) (lf 918828887084204072) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 8412724216084984234060) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 6493920521460625080328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 3416479) (lf 1071946878650482724) (lf 385055)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 137997836943368) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 10256524826167014998022) (lf 1144008872681259052) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 12483117114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711852185) (lf 1130511268944838682) (lf 16711852185) (lf 16711852185)) (node (lf 2007229) (lf 7010456379322219577356) (lf 2007229) (lf 2007229))) (node (node (lf 1279072873855746060) (lf 954873081494143048) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 1130514568956166192) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 8191075026037589147668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3211615) (lf 909828290133966874) (lf 188423)) (node (lf 1035927981061849222) (lf 16643981352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 1008926170412744794) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 7453160220494521352200) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731789) (lf 10201653272) (lf 891803991053746214) (lf 2214731789)) (node (lf 7449468971) (lf 7527172396562072010796) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 137998105182220) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 7305766411889671651336) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 14630469643) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 13691076684) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350227) (lf 137999447359520) (lf 122610379350227) (lf 122610379350227)) (node (lf 140203773386943) (lf 738667311682322444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 1144030862913814612) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8486484160886587736122) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 138001460625470) (lf 15101321377) (lf 15101321377)) (node (lf 3408169) (lf 828755799856988180) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 828747003898052630) (lf 548875)) (node (lf 1335331) (lf 1026904284635398168) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 9150539933640156676168) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 1130525565817438282) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900803497552822404) (lf 3457383) (lf 101165808025632) (lf 900803497552822404)) (node (lf 58827831861283) (lf 954875276826345512) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928551661581) (lf 137999716098084) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 720650712538939400) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422773267) (lf 100059182333963) (lf 891809490222497840) (lf 3422773267)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 2089207) (lf 999873891047030792) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 837769595577647158) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732696719070832476190) (lf 139653010145376) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 794717) (lf 1130534359360454692) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3293511) (lf 101165136936982) (lf 1597579)) (node (lf 8338730055520019054755) (lf 7379517368183718068248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1117002666804592712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 6272523563778688778248) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95117487743109) (lf 3252619) (lf 828759099465662500) (lf 95117487743109)) (node (lf 26941055082509) (lf 1117018059967332392) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1130494775062216712) (lf 5436465227) (lf 5436465227)) (node (lf 1949932) (lf 7010510420318724866056) (lf 1949932) (lf 1949932))) (node (node (lf 117108257235091) (lf 11543863340) (lf 891817185193279550) (lf 117108257235091)) (node (lf 105015777091751) (lf 119858981978166) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040021) (lf 134700241584150) (lf 2040021) (lf 2040021)) (node (lf 1007675) (lf 666609717644263436) (lf 1007675) (lf 1007675))) (node (node (lf 981886983952621706) (lf 1008908577555300359) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819308721) (lf 9371783759039157452854) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451407) (lf 138001058709546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 693635711844433940) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 720660608143589402) (lf 10000343173)) (node (lf 56628003282983) (lf 94565113888808) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 1026932872340865100) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 7453151213295266594824) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 3539325) (lf 7305703377987562766374) (lf 1187979)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978770998051014) (lf 1130484879725854732) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007267) (lf 828759097586614280) (lf 2007267) (lf 2007267))) (node (node (lf 100615582834835) (lf 12483354682) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 119860189937736) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867118911640) (lf 1130525562596212762) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1126034063100707004) (lf 693631313797922828) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 4228128799) (lf 109960491778120) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 7527172404258653405242) (lf 5570617411) (lf 5570617411)) (node (lf 14967070879) (lf 1130534360165761072) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 6493992585651732906004) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3342687) (lf 8191210137324945391642) (lf 1237127)) (node (lf 22542605918217) (lf 954863182198259752) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1035947768177016922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 5903651732698609958920) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473609) (lf 900803497418096664) (lf 828759099868315690) (lf 3288473609)) (node (lf 1450033) (lf 8486403088396713525292) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1130534357749841932) (lf 1794259) (lf 1794259)) (node (lf 958549) (lf 855758702970912776) (lf 958549) (lf 958549))) (node (node (lf 1261025489527668744) (lf 15301640199) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1130534359092019232) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148555359906676926) (lf 828755799320117260) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14966579351) (lf 1144034161180262490) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 1026922976736215098) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 891813891221798932) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 828750302432985110) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 981894677043822664) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 16442523728) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3441003) (lf 87967910199328) (lf 221195)) (node (lf 90068884532267569981440010) (lf 112157300195368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114897932) (lf 16845283408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076833839) (lf 6272631650169745866760) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 109960223064104) (lf 891820490707484740) (lf 12013707411)) (node (lf 34638307680295) (lf 1026915280154820652) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 1103472078725873686) (lf 2023647) (lf 2023647)) (node (lf 2023607) (lf 5903624713299868942348) (lf 2023607) (lf 2023607))) (node (node (lf 6789122479188201341064) (lf 954863185889493046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325087) (lf 139653278580836) (lf 12819325087) (lf 12819325087)) (node (lf 15101305051) (lf 134702523793446) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 675621313334919188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 8191246163922941165590) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 8412670172889455689804) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941351) (lf 7453115184498247565320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 101166076461092) (lf 7527046280383705464964)) (node (lf 11068532859376786243596) (lf 139646433312808) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 138001058430984) (lf 5302214727) (lf 5302214727)) (node (lf 1933488) (lf 747672310303211528) (lf 1933488) (lf 1933488))) (node (node (lf 116558434312338) (lf 900814488306286599) (lf 891820485338775620) (lf 116558434312338)) (node (lf 105015642841255) (lf 12214681654) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843353) (lf 1130491477735243802) (lf 1843353) (lf 1843353)) (node (lf 1007725) (lf 6272568601973985820684) (lf 1007725) (lf 1007725))) (node (node (lf 2214813709) (lf 1035930178205564986) (lf 2214813709) (lf 2214813709)) (node (lf 12685090977) (lf 8412616117599299239990) (lf 12685090977) (lf 12685090977)) (node (lf 12913288357382577569822) (lf 1130514568553513002) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 6272613642368306118676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 828753601236353050) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 13422362664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532530700077006856) (lf 1117004865827848268) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500738601) (lf 5682272789415183171592) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302667) (lf 3506559) (lf 882806693175001126) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1130491476795719692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 882806691161735176) (lf 2023651) (lf 2023651))) (node (node (lf 12282175639) (lf 13422362635) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 13422641224) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 1130493677161185312) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975096895) (lf 828750301761896460) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375596059) (lf 1008918476045942860) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8486403096093294919738) (lf 13356277955) (lf 13356277955)) (node (lf 17114587295) (lf 16845832272) (lf 17114587295) (lf 17114587295)) (node (lf 3326241) (lf 6272640663966070390804) (lf 3326241) (lf 3326241)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 6125057710773940551712) (lf 22541666230281)) (node (lf 57727112241161) (lf 954865381221548072) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1026943867457142880) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 7010456377123196321800) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1008889888475185176) (lf 101166479114282) (lf 5436219409)) (node (lf 1369121227842879504) (lf 8043699245025388494892) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569875) (lf 1130491477332590612) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 882780300735184904) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 15436144742) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 136353669906516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 1130500274499485732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139))) (node (node (lf 6509830175) (lf 1144037459983581280) (lf 6509830175) (lf 6509830175)) (node (lf 55531042086981) (lf 8043699260418551283784) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 138001863278660) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 855765300040679444) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 720658410730946582) (lf 1335429)) (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1008916274808094792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 1130534363252768862) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 3309935) (lf 7305658340891777351716) (lf 1269899)) (node (lf 102266125508746) (lf 1008926169741606952) (lf 102266125508746) (lf 102266125508746)) (node (lf 130305886822541) (lf 1130484879457419272) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 7453223270889304653832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 123154362794024) (lf 108864000032838) (lf 14161207443)) (node (lf 65425170161703) (lf 9371981911925203976236) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023575) (lf 1130500273559961622) (lf 2023575) (lf 2023575)) (node (lf 206716307161204) (lf 6493920523659648335884) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3959644179) (lf 1035927978913873974) (lf 3959644179) (lf 3959644179)) (node (lf 17114325151) (lf 16643981418) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 6051225691885624573972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 6051252716781923729434) (lf 2483101701)) (node (lf 125355869642914) (lf 1008889886529028120) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 5682263782215928414216) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 3187075) (lf 891802891542118436) (lf 385041)) (node (lf 103915460059301) (lf 112161729380396) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 1130514566271811592) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 6494019600652427411464) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 981879286095626284) (lf 999907975907491910) (lf 1237015)) (node (lf 135802505322647) (lf 116560715481146) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101239497) (lf 1130496975293464602) (lf 15101239497) (lf 15101239497)) (node (lf 2056413) (lf 6125012663782550487052) (lf 2056413) (lf 2056413))) (node (node (lf 10478164982626674442252) (lf 1144016569262653498) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 104466222612640) (lf 8043699250522946633782) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025195679) (lf 138000118644778) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 7231844334202947633172) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 7453250302382673575962) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 15033172008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 9150566961834990714964) (lf 13490495625) (lf 13490495625)) (node (lf 61030211084363) (lf 828744803935240200) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695903) (lf 100064886702087) (lf 999900283486847014) (lf 1695903)) (node (lf 4228259887) (lf 8043618180232095678508) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 138001058463756) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 999900281473581064) (lf 2056403) (lf 2056403))) (node (node (lf 12282224791) (lf 14228185172) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909034) (lf 119860458373196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 138001058627616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 7453205258689818394636) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805829787) (lf 981901276328181844) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 9371864826031473524794) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 138004682702958) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 747678907372978196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 6272640670563140157472) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 918844280247222312) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982156300426) (lf 9371981942711529554020) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 693629114774667272) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715081) (lf 83569997447179) (lf 891806191687614506) (lf 10805715081)) (node (lf 1450157) (lf 918828889097732140) (lf 1450157) (lf 1450157)) (node (lf 12544308438262509879316) (lf 1130496974890811412) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523800679) (lf 8191246156226359771144) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094462601) (lf 868363) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548461) (lf 126458467762266) (lf 1548461) (lf 1548461)) (node (lf 9224371956382669815962) (lf 1130511269615927332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 101164465651724) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884619280) (lf 126453166194790) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681115943860034904068) (lf 918844282260521032) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1035953273856082082) (lf 1130514570432561222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309873) (lf 8191246162823429537812) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p42966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c2973c307070a0d82972c0fb24b54b8e69f866b1a954b8607f817901114b7e8ae8ca4a5bb13342ec52b1897a12e495852db8c7214a296cc7310e6a07b419883a8a5af03e492b5227822a489a96ac21d047947ee06980d723f54afe95f92d5199e06d466a52d5837a06dc67a52d385de4b4639e86b6a59f01bc0f6833102c14b36036817f066247c404452aba55634440e58d148d3701a43d387e1019a1a6c12f52cb85264b2606692350fd51fa645f87e8a58f03e404452c58e6636dc8d08db48eeb01a417080cd0f421dd4961c7f905f1493e0508735053e0a9492752c1915e1f7a95fccd719ee06ec69b52bd82fe022295dc1b519fd4ae64578790a56f1ccc65f91a119794aa6034827325514ad60338146a5671ccc25d84bf256336848d08d9ea4cf019c933480b91a6202a957c7332342380a956c0f301de32a2955c1cd03a634da3fdc7eb0ff60bd2954c03d00fd4a9e39a87310dc21b540f183b106920ea2952cda10c4e37fa3cdc8c10f354a8e18a9206a5431ccc69d8d4b0c4e46846a451578d921cec8ab88a48ebf1e2c3af529f8dd61e2c8e6529d9c06149c70a52198d92486443e529b91821faa935d26b0fbd4a660349286a52f1e8445f8798a52b016405b5257813a495a949c4bb097e37fa3c1c831019a1e0c3d5477f8fba1f8c3ba877f0f1a20bc93052918f4a03323bdc0cd0f421e943ba877b0f1a20ac930d26101054a3e06684290f4a4a36457882aa51701a40358d9ea513083c1515287842e0962942c62725070f3421752818c4e10a293fc031054549f639984bb097e371c8d08dc4848f027c123400981320aa40748008a4f7468470252799a9246846a5527780fe000c0a252758112013c0288cfa8ff723043fd5273809e0222938c1b71ab549b693680cca4d349a4066526f915e1ec2936c7b124d722bc3d252698f4e461c0a25267819a1e943bd87b10299499606687a905ee1ffe3bf87fea4c7074c0eb8d2ca4c3001c214400985c21ccc17992030ff20024033806b0eea347469387e923420a4c3358d28a4bf025c04c8d3ea4bb1a4c564525b813a47ea92cc8bf0f59495e02680b2a4ab19ac2ad8aa2a45b019c916525380ce00fc076816923ff01fc06691ff0f194946038832f04c51f1644e87c49aff35fc65684451b01492618a9248a49f0b740349202a437486c3ee524d83a60512925c7750f5a051a924c2f3232e095a923c8bf0fb949160368088a48723043e0524185b248fe10f82a2a47b22fc413523b896201ac0eb9239819a1e943bd882b084d48de06687c1246b23043d15233a3fe1f42687cd0f036e027467752318e6a1cc41d4522f8dc21b540378071069247d2916c10d245703343d292298ef61ec40a3522783d2476a912c0570165488e0898160a4431ecc44e87e0a43f051403f921d8f5a486e45f878ca433234c45252178e6a4856050829ea2ff028c8bf52138efe1f8a908d1a10a51483e0268088a41b235444ac8c7112947f68fe8e1aa40b1f8c066877f0f51091e39a8733240908fe11f801f048d482e39a87332413027c0d75207842e095a902c11b0365480e1799201819a1fe48ffc8bf0f4147f639980f705e61fe43ba87a1019a12bc25891f69a1f06d40db8d0f19de47ee02a80b2a3f31ccc25e84b923ef382c8d08e12a3eb1cd439880db075147ce8f58d8ea3e31cd439891ef81a60ea28f6c07123d70874131408f80da023a8f4c50b0271479e029808ca3cb1be43ae91e3a2921c6a8f0c02123bf00d411e51dd8dfe23463ae878b91a21e2c461c8c30e75476e39a873323b3027c0d951d78e7a1aba8a5c6f922952026351876a8f131e2440451d5844e08a437447878f0e22ea8e0c58f2381474e0ab8348a3a31bec327871aa39f068c0e051cd8df2470a8e5c30b006d47268c08036a38f1c043af480391a6200a8e2c851118e21ca8e1c7290ebd1c7e375871ea38307e42f148a991521b228dfc7cb10a722dc42951bd8e621c143b547bd8f0e1ef28ddc86310f2204a42dc8d310b51e163c28807064d46e62b086c910be22dc45451b78e6a0dcc1ba830f053917fe2ff86e8a36b0c0c07045ff806200cc2ff51b3845a0a728d8c4e109ce0fec00b8823117e1dca8d7c5e1235b22d445b8874a3570074019841aa353465415fc0a1043e0a7214dc21f057e0a6a8d3c39906e5469629385210249468e03681010111457e1ef915ea343028c26183df0905467e0b88113026546765478c3d0cae30da8cdc1330062090a8ccc2f5232f1f7445f87f886ef1cd41be8376a32b1cd41bb4817917e205a8c9c73123230dfc3a7518f81aa037c106518d80e61c4c21e518b828e46264169187913a1eca8c2c0d901ba00da8c1c73b110222dc46451818442088c374517f898a120a8bec185026545ee3579179899a03828bbc59f094d45d625784daa2e703fc0f08179041945c607f806d031e02228b7c0ff00da064422f808aa2db061c2a74865917e21928b5c59f095545a6398873517e1459e03681010119459626b9163904e458645f8842a2bf028c261847aa2bb32fc2ad8cc2a2b7157c8acc73b10b6455e46988c2a2ab1bac38e860722a722cc43fc8c710fd45462cf874ea29f1cb42c384670ac9453631c9140a2971c743ae91499162451e46988d0a28b048c0d651438dd61bf438f5141844a09aa38dc6eb0e35) (q (ReplayFast.packedGroup 6 0x9f46984695848e035c39987350d2a28fc9ad935d19a133de06b8735240e095c9448d1c947f07a40ef93028d2b077c03a8cf70d2a03b49568d5c8d2b33dc9aa819911fe077c0f581c901be019451f827304de35746bb8695113a4dba51fd35503be091c0e480d70e661cd497582e9243e4cac0b48a3ea6d7035c39a920704ae4c869448d5aa43f0194910886d0fc6095c0088005243d33de9aa81df03d6072406b80650e6a4dac97582e919ee4c846b48169244221b43f1920704ae49de9448dbaa44301943ca87b524ed33de9b592eb05d24d540ef81c900ca03b40728cd725de4d2c67b8d5b02ce0424903922102894c869b592eb05d24d540e480df00ca1cc4990889d0f4e1f8412b825d001a186c06686ab26e713048fc5321a6d64bac9aa824703d21b8436a8249069a1cc4990936f26e629ca935d26b04b94dce9aa824703d21b8436a8249069a077c0f580df0e7e1b7439887590b5235bc3558d6d0c86359c2f58453086e2ed2990d36b26aa091c0f486e10daa09241a6873314e14bae9aa81e903be072403292eb1ac203b40b4932100fd4dae0ef826f04ee4d7c9aa819911fe07ac0e480df00ca4dac34a889d03be4dbc6b653719aca46846b1536f8f6607249b6c06502d2052a9b5cd8d26d34cf46df5367819a0e443d39365913a206a9b1cd5b267a355a9afc0ed1ad94cce0e480d700ca1ccc39a8169266605129aac1e926be0c749aa936184ee37b2919c0cd246607fa9afc1df03d21d041e0824726b6334406b87330e6a4d760d8824703be345408a81bd19e14d6e12381eb1a5a4d5c0f48d2305d2077c68a80ed039201949ad80cd0f4222fc3c692ef19e200f40b5807f04de4c4c68c535b8132025468e9359a69633429abc733097212f469491a11a4d4d560ef81e900ca0c749758d6101da05a403f878d117e1eb4976530da61a0a8a976c1e903be35840b481c900ca4bb4680cd010212051a976c0d725d94d4e6e1831d1a3d1a56171821701321cc43d387e1019a097c30d86950d5647e470f523f8e621cd497a5235802e033491a87768fe321b43f84d778e6a35dc6d680a1247d4d469a88d52a67b087c99e535186b637029a7c4831b8d45f602d917ca69b207c418534b813a1cd415d829ea52f4a5c066534980ae0b049a3c21f04794d163d180cca2c3033426e91610f414d0e07692f31ab14d060508a42a67f06dc9898cdea67b1cd405082b905414cae0b3932aa6770ebc1a6533985fe0b5299bc21d24a14cd66ac9331836e336a994c1b719a14c7e0868144a61f0d6c148530d806206c2974c099052148c63759230a5b71a948eb5227813e1ccc39a930c91ff4b3497988fe94871cd498f48ff835e23fc9668075069e091c37086d5032e489c1a348ffa59a091c04f87330e6a23fc994816b02d24ba46784a3fa5d233da51dd2db0d5523fe966933103d607a40e480df048e1ccc3988a4314764c3c47f8a3f1a5923fe39a92cd013e1ccc47f9333820e06c247fc0ed0e6628ec47f873514661cc45218065259a027c0d78315028a1eb43d988bf113a1f443d381ff0b5206c46f48033070e120c0668e0f095e3852987c73314761cc45218d69147f16a49878a3ea663482c966532f91aa2036463880ca65b49bc3e9532b82d63452994c2471a2a059c98ed2ef19ed4b3696892cd19ea4c74036804f0202062c044531d994a4bec0d786e10daa4c746888347069e0eec69b8169144d4c9e17f823ca63b4b3467a9311022629949938d3b04de4c72993c1af0666350a992c84d2647207c3cf53218f1a22fc3d6814aa63b34e498dc05b02654b360d792cd069e350a989c09d01fa0b1491252cd835e29946a18351144e2e7c96693131aa14b3698e8ca51a86049c966931aa63f0894151531b8e824c6c8b891a307814c760d78d4314ca289c0b3816b1a2234dc19983bb1a7609cc6a0531b824e1cfc36686df00be1434513812b16e91c7638e93198e7622cc46388c4a62f1b5436f817d0a514c56044930d803a06c20d7cb37261a06bc3988385174149ce06980db24e54c463a0817502e20efa987c73f0bd51e1e3c38856a61b1cd45a341af8e6a2d1c0d78b36a4631be438e41af835e374491881e91a8506be3988735035e4c341d45229a4521fb2986c1af23ea47c41d8931504624c440f481ed03e234dc6888d4f261a0d54987816502d249d4652530d8e664c5a0d7d31526221ccc9838d45035e370c1dd8d61241607ac6f4930d262f2e042d4853717154c361aa823101b6034c0f58de9261e4c340b49275197106be04f87410e661cd417781af07812176463885ca62b4c4498b8b9f0e4e4c648e3931511a94c663998b810b5214d45c553178e02299439386eb26261c744599315918e203497353138d9a1b7439e86570c262e4a986d30d02ce014465c52cd99ea0ec469b816502d63444652805125994c463988ba0a61f1ccc3988a43147616a429a8a3ea61b05940b38d6122e232e2985c6910d6122d645b88b4a6131ea406653079a8a091c69141af83be06ba982c2471a8521464638850a6071d041e053018906379297fc2a31b614bf60348735240e095c9448d3ea5f70ebc6a152f99bca12ec6f752f7813e1cd414f52f583d20ea2979c1df24154bc63249154848f079c12352ef813e4bb6399873525d14bae04f87330e6a00f468092e9822a) (ReplayFast.packedGroup 6 0x34ec04b81c901ae019439a87ad1b220a7c15282ff1b2603bc16f92648f5b04fc34a8d59254e367417281e51b4a47cc3d68d930fa70eec6cd47ad84d634ec04b81c901a6035c03280ef24ca0a9415482a719b648946b8469599fa1a5496883af1b351a560f8816901da09ac0e480df01ae019439986951b9e1eb43e987d5115e22743bc87910f621e9c67a807f04e609341258d411b96025c08680cd002e12e41e3934e99eb05a40e480650006051a3d6cdcf03e205a407681c903fe33d43d688bf0ff24cac9998dcb0bba3722999c2dd05f14cae13982771b9933d60e4816926661d040fa8dcf078a09ac032932b1a72051c083810919ea4cfe02d818d02654cce39a8dcf02d203b413580d700ca09bc98e878d0f2222fc45787ad0ffa4cac6a082dd05e60a94153829f1a7d4cae0e4924b821a051a6e7c16901da09ac0e48065075e350c0868dcf1af6492c98e4dcf84d64cfc6a1469584d607246e7869524534bec6a046958392373c0b480ed00ca025c98f87ad0f6606dc45f889d0f1a1e9c3f0931d0d2a0ebc914531d80ca09bc01f807ea453337c9898d7a99fb05a4076826b039201949148cfd1b9e4c746a28dc3263e1eb40db88bf24fa33843c68081262600fc6be531d839248a467e816901da07d406b80650e821cd4174921f04de09dc98e829f26564c7c3d881b7115e20641e0838d06b633749898d74a65709ac6a8531d83ea1d0497fc2ff078133f6914826b02d203b40e480651a76367498f92ff0f62336c0da88af19fa20648fd931d1b220b94977c35b071948a60fa826b02d203b40e4806525de34ec6ce8097021a4bfc66d81b519fa47ec152931d1b220b941ad9303262635c4109922905214c76152806526960b046c98d7105be09e401f82f300fe4ae43fe52ff84d606dc69d52ef84d60c746a2809701da04fc0e480d301ae019493e8de725da00e401d803f008233846be8de1016602d498982a509324d4c6f2827305ba12bc90152ed84d63514086816901da072403280812497492c3c6528981ae1cd4107821725fd49f60fa813f04d607cc6f38449242314546f14dcf82d203b413982dd243d35fe30d86aa947f06dc66e4a3b9b824cf46c746958392037c3988d77042e0b8c066825f24fa186c3558dce84d7035c399873503d61a5413592ed1b4909ae0f5824701be1cc49a08d7f147609ac26084b3097a47e435586391c0528ee39986d50dbe026404d92111b6d09ae9a081df03d607a412381c900ca09ac6d88d5b01da28ec51f80cc94774d0406f86d50e621b7c1768a3b1b8128fe51f81df2682356c0b4928884d728fc0ef824704d64cac0b4931c84d74bbc1358a3f03d2072406f80db01ae01943998735036200c40198107090605143d9889d0f4e20b406682e505ce09946f28def0c3618e49418de2a51309ac51f81c900ca4a243d252ef83be4de2944c8af0f62052a6bfd34104d628fc0ef81eb03d207240328de91ad236ec076809905ca35fc06687a5115e1ec49994d7f83d6037c06b87330e6a4dbc9448e0e84d728fc34a81df03d607a40e480df01b6035c0328733062a35fc6d28de91ad24d0407681691b760264172935d1b1200fc977925300fe1e3445f882726de383c8d084831c0a00d41e383d904d637e430d844508554dbe06f8731096e12ec7028e1f268718e435552ef9afe07ac18a86951b4a4d746c4827d1c3935fe34a80d70e661cd46bf92eda5da4c346c852ed8d2a4bb48f98a3f03be35640b481e91b3a4d0c0e4806501320b9406687a1117e1e346d4808108a6368a976c03d25de33f2958c0650082114404051f38e664ac26bfc0df01ae1ccc39887351afe12e426084bd23f21aac31c92891bfd35fe51f8d7f105a22743d992ed23e600fc6bf8827117e1e349a08a3f03be01949bd8d5b01da05a49b7807ea6fb0bb46e0537b9afe20ac45787a503be0724032809905ca03349bcc0ed26ef03c46b351f39afe20ac45787a5062a077c0f481c900ca4d749bc8d7d1aae026417280ed019935fe18a80db23e64ddc8f580df01ae019403a87331b0646842418d81078e0f646bf8426a6f34d049ae8d74a6ef47cc9a08315147e077c0f481c901be036c06b873304c600d42418d651bca36dc04c82e524a609f470851f3a6820c5451f819911fe077c0f481c9013647cc3358db11ab60bb49ae93759aea494c9b7c27d1b7d4d7606d91eaa3e70c5406d806526ba4dbc9ba861b250647cc31c91eb1b0147ce18a80db23e54dd606f80db0e6209ac355821d1b1d4dbe04d9341147e077c0f481c901be1cc49ba86ab01364d04032861b250618e46f18d6326de36d29bacdef1ade37049b7c2e524a54d7606d806504c609a410e861b25064d6c6c7827d1c454d6e31c8d8104fa3822930c445085128fe12381eb1a5a4d5c0f48d230d2a346c9a08d1d05ca077c68a80ed0392019404c80cd0f5221b444f87a5115e20ac3d088bf0f1a066447f80df01b6035c3998a3f24c234cc3358d29090600d495693558c360992930c0df00ca1cc435586390c36349c698844b24c128fe12381eb1a5a4d5c0f48d230d2a346c9a08d1d05ca077c68a80ed0392019404c80cd0f5221b444f87a1117e210c06d8a3f1a320874132861b255a34cc31c8d311a4e34ac22592eb8bba1372956c7590d4128fe1238a3ea513120c01981b0947f))) (q (ReplayFast.packedGroup 6 0x22fc0dc4185821607840f687410782130434a826b0392037c06b80650e66061447f8d3b0f5a497c69f92e3019a19ac8d084830f4a4a846a483c707b222bc6a3882b24c11eb613581c901be036c06b80650e6a0a8c9a5933d006a083c66a8d39012a00ec13780cd04061e8430d8627117e35240dcc78d269d06162608695021607840f681c900ca025c06687a50f4e22bc44e882b10d606140dc87ad1ac2154c6b247ad89821a540e48065012e03343d288af105606140dc87a7113a21ac08581ed14d61d643d6855b1b6e4d2c0db8ce494d736c4516d34b036e33823d6c1c90b6d154e3ac855b0b6d06e606f80d700ca1ccc39a8463090600d41e383d9054636cc6c881b92589061634a81848373189c930418581ae037c399810b03da078426081c900ca025c06687a311821fac41c87a7113a206c0c28483078e46843d288af105606e46ac8d671ac6112494041b98216078406b873301be07b426081c900ca025c06687a311821fac41c87a7113a206c0c2847f090a46843d088bf108606e43ac835b071d06e66f38de30bba112426b4185812e13040e487330e4e1cc439a81b90aa636749448c911bca156c3358be9052631cc238847306ba1d4c0c245538e661c9c39887350eb20d6c5f5839317e2156c2ac85530cd219846d08c95063e0c5c8ab41b98e661cd40dc8d608d3719ac5f44695821607849bc41b99aca0d6c335855b17d1042e03c800904d6072406b80650e6a344468d8d2d012e1a549ab810b1a3a0a8c10f8d1904de06e469982eb0d36080c07780e526b2347a34dc6211a6106e6004826b1a2201e469680d701be1ccc39a810b1a3a0a8c01a84831a52156c68d821f1a3209bc9ab8695012e0724032873f0e621aac30d81b904060ba469192a71a2a34ac2f585dd153d080e90282588217002403c8d2d26ae346c34a826b1a22025c0e480df00ca1cc4171810b1a661aac30d820304b21f8c43687a9019a06e60788d2a8217002468d82e300f234b49ab869504d6344404b8c8b0392019439987270e621cd40858d290ab619ac6398be90ea61d641ae8d23254e345407680cd0f4623043f58839052611c423981858d060f4c1ea81b922ad042e34a826b1a22025c0e480df01ae019439991a108fe120c6938485006600841e383d90c4e349402084450852209c414882b117e230445788230eee1e941fd8017019a13e408580ed19e234546908185026901e600481ef1a3601e4101c2771a6101e600481ef1a361a541358d11012e07c469182e903ca345407681c901be0194399873100f2096430d869b0d56347c69986271a4e468469484bb019a1e8c46087eb040634741ad866b052d1a6e3a082ef07811a5606b8735041e085c1518d1c80f3019400481ef03e2348c1358d111a36079468a80ed00f20ba43ee88bf0ff21a5417c93528d2b07bc00481e51a2a03b41358d11012e346c0f88d2305d2072403287e310da1ea406687df115e20643f680df0e661b7436a87310406347410b835b071e0a5c34c8d330d56190c69591a1095e34a2101c26b03de34440f28d1526964ca203cc09705d2072406f80d70e661cd467b87e30fbe21b445787a9103203341c6835b1a3a0a8c01a84831a5212bc69540098dc21b5409f86950f5a00241c0834d00f20c7434d8203021a0ba41c0813f04d607240328a2d03e629ac536821126552ebe39984bb097e4dc2535c38104d607cc6ec83bb1b9501e634a87ad00120c7409f86e10daa0e041a6869b04060ba403280ef175e01e45168a6b1c3d28b618e869b145a080a535c09705d21cd46ae8dbb06b629aa6aec1c901be035c399873505460a7c01a82a50906480c25d8e0e80f30194174831d0d3603bc5d78203012e09ac0e480d724ca01e46ae875909824d9a6aec73523fa4d44152829e975f037c39886ab0c361dd412e420385d209ac06b820325fa1f8c43687a90f2a09ac0e480651a9a354407884b308a6033400080828d3709ac13b8d5104ee09bc139831d05d2072406f80650e621cd404b8d711aba4d7c9b1821706b62ebc1c68819103622bc44e87df0d36097c6bf8d6e9ae309bc139831d05d2079467e8a6d80f20d6c6bb83bb0b5f36bc99e8d7a80f31ccc39a8079175100263d685af26c209ac2d78d450d2a35843d6813f0dc21b541a6935d1ae229b46e8826b1a8a025c94481c901a6035c032873507764d4c07782dd232e37bc2609203054a0a7c6d88009054e33849128d7ca32f0b7406f87310d56186c12c8775a32e0be22d7c13f0d2a4d746b887ad254e16bc3ba82dd05c635746ad82ff242d1dd61358d37012e072406f80d700ca1cc439a8d5f075e357407787751ade1aac30d82f90ffa22bc3ef8259250e4c829b5c2a31ab51dd66ae84c10ee94d760f281f11ac14d3e21e843f0105229e46388a70d9129b6944810d03920194536932b9b9e095a536c0df01ae1cfc399873d0e6a0b741718dc31b620a8c9a5803519c2120c6f384a71bca1224536526580ca04340e4936b1b9f1f8c43687b5029935c66f492a71ad133f613b8e1c945b0c741748a2c99eb085c1ad8bab854a0a42516c1e5021a0724032814d0f6622743f0936b0b5f09dc6b642039a9e079469b4079821a025c0e487310e6a2ebc2d785a924ce2eac1018533145a01e45d247ad8d2a35640f28da523e604fc9538d9d04d6) (q (ReplayFast.packedGroup 6 0xe0c06f8d8f1ba51e463c880869a1300241c18d092543037c399929326e638149b78cfca527363c70284b31c0534260049341070649ec0f6928105ca0d6c135925f0392019439980cd0f421e8c3d388bf1182227442187eb103606149498e051c3e35a48d081b5036e383c6848ce90cd647ec1528294a5274a04172835b0ab647dc3ac838ea3ef1ccc8fb41858706002406f8d8f1c0a358c70481851c054a063998de31bd246842ad8de4a4f74b142ad8dbaa4f319ac6f243838706475a93bcdb105ce37ba932c7590b6d498606f80d301ae1cfc399873d016602e4010805909061282925c48508fd19a695d8d5a863319843348318828f059c0a34d199a3a334468c91fb1757084c5d5522580ca05a40a3520584d20c541c651fd80124d0413588ff23f34b8c6a951f38cd611ca51fc0092682356c1358a3f1a7d462e172937c9bef0c541314d21897e12c470d4383884a4b44004934104d6037c06b80750e7e1b3439986dd0e7a1cd41c184bd096e12c470a8db91a9a386470681f1089611fc2418de707b20d6c23086111bee12ac5ea86032626361a1c1c0df0e621aac30d800904d64d0492f81c901ae01943998d21070636fc70c82e5089203346e687a509b222bc242882b08fe10a41e68e108707348406f87310d56186c13580092682497c0e480d700ca112c6e6918b23e610b492f81c901be035c39987310e6a20ac41688af113a1e943d980cd05ca356c69f8db903c2136468e8485021a11fc0a68db707160e0c2ad8beaa3e7019406f81c900124d04135925f0e621aac30d8d21089647e40f291f31b7547e68c5806501be0724004934104d6497c39886ab0c3634842258d5b23e70b9406687ab269a47ca8c5c06501be0724004934104d6497c39886ab0c363484225918b23e620ac41688af113a1e943d980cd05ca34fc6dd81ef1a3a05a492551f380ca10b28c5c1f500ca035c06f81c900124d04135925f0e621aac30d8d21089637341c080db0b4a07cc9758db905ca1dec13e8d871bae0ccc8f54dcd8e66211c42688af103e20ac3d58429019a0f1c1e682e5090636da698c5dd22c13486968826b1a424bec6a24d2181be1cc4355861b039234846f68e1903c607b42248d6d1b9a34c2690d2d11a42462c6b083bb1ba1462e96883af03c6357a690c44b01be1cc4355861b0392019469085a503e208dc0b4810d23e6462c21451f3800e4bb2690d2d11a4237a48cbc3af1bb1348622580df0e621aac30d81c900ca465c0f68d211b9b04346e6519781be035c3998de70bba137442388af105610a41e383cd260134860fa92d104d607cc1d78d209c474ae44234dcd80ca05a40a391890859370e10d82191b271a0c8ab4d8f8e624d0a6bbc2e506b6004c00a81a508d60a5a6b8c03504c5357621286d50dbe07840f285288ef701943bd4d258f0610b2190c4bb06412ebe15382f286431ccc5d784c11a490c66190831922ad349625f81e514d533f68d08e0e99ef05a498f47ada526382c25b8e12846f37a40f78d2282171e8406640798f2222bc3fe82f88013042c0f080091ab203b41358d3b012e08dc0e4806500f236948f980cd0f4222fc4218da91b4606162ee845309b9002611b80df0e620614355861b0216078403c826b00ca00246a78d69012e03b467b87ad01be1cc435587330dba1b543218e15234212bc7074cf7801201e467e47ad839203343d288af0fbe035c39a8203250e49da004c23701be1cc40c286ab0c36042c0f0826b0392035c03287330e6a1eb40048d3701da33dc68f82a3006a083c24182030136352a68fd25f1a7e085c1014cf78e6612e425e927880131eb411b80df0e620614355861b021607840e480650e66025c0048cf726ee080c25c84bd26e133de06b8735041e085c9b54009812e1eb4004823701be1cc40c286ab0c36072406b80650e661b7436a873501da190c21291a119ee083c0088005042e0a8c96284b90ab603343d087a30f4a1e9c45f88c1115e22743c687c10fbe21ac03f81a504ba0e140fc85b299ef080c2598c8b897238323d6c009030a042c0f0807904d609cc13782771ada35443d68dcc94db112426e47ad81be1cc4355873f0e661b7436a87350c8636342f58e1923424cf42ee8e111b7e156c34ac35b17c5002611b80df0e620614355861b021607840f680790012072403293071ac24a246f4809701da1a549b082028d2b1ccc25c84bd1bca46846f14237821607840f68009046e0ba416e82e3260e35846d88a2d1b8508de08581e103da09ac69d8d591b3a0b9416f8d911b264d2c9984185821607b40c281b983720bac1768d9c837336ac1748dee830b1a5408581e103da01e413581c901ae019439a81851b56354c6b78def1c3e47e404b80cd0f4222fc3c687d903723704151829f041e087c1528d8f04de00fc1018083046e192c71141b984d6354c04b81c900ca47e406687a311821fac069835b042e0a441528d0e830b1a5408581ed00f209ac39981851b4a37a46a781b91b760d6c3d684bb097e29ae93d8e0e8f5b06e46dd821704d6353c04b81c901be035c0328733019a1e8c3d288c1115e1fac41582970cd6383c8d084831c0a0f1c1ec862724c237e20dcc26b1a9e025c0e480df01b6035c03287330e6a0a8c01a820f043e120c6c48e0f04de00fc25d8203019a186c31387a11c0a) (ReplayFast.packedGroup 6 0x37e467482a5252909ae032873514860a8c6d2821f05d209ac6c44185830a03323a9c8bf108613621aec0090e7e1ccc39e8a3f06ba028c3a9435d947e068c1ae855b00121cfc39a8de51c1a4b441d98bdf0bd635942ee89b097bf46d41d7922e947f0d742ad86d50dbe132c2638c990a510d76004873f0e661cf41ae80a3098e1d4e23f8483005245a21aec35d05ca2f7c2ad81d70346025c032873125da383407884b3019a1e843d187a5117e230445788430fd620ac3ef87530d56186c6d68dff1b1e368418e821704bd1d4e70684b301e2036406e875286bb156c0eb80970e6628fc1ae80a3098e00a42414bdf80de068c004873f0e661cf41ae82e517be028c263847f090645a607083d9095637be07e86b697bf156c0eb809700ca1cc470680f1096603343d288af10561f7c5ef86ab0c3636b46ff8d8f1b4238446e1c277250d36b62598d9380ca11242164bdf812e156c70680f103ae019425980cd0f4a22bc41587a311821fac3d088bf108601bc06c875381aa132c6ff844917be1d4c1484ce58026109a5efc065041e005410b842926aa36823a9c73f0e7a0a943a980b30172016425047539c1a12cc39f87310e7a1cd42538ce501562f7c2d484d686bb156c0eb8097147e3244962875306b928fe39a8e0d1b6e12cc0508a4305460c64107821f147d35c601480e09abb4b646ec4c999bca4b646ea4c918e6a028415180350e66131c2414a3f80ca1cc46ff8e0d1b42360c26580f109660ba413786ab0c36080a3a9c4bd0ab6025c004873f0e661cf418c80a3098e11fc24183d909560f5607d80e08633019439a8db71c1a028452180f106310f4e32186aa86bb12f42ad809700121cfc399873d0e6a0d7405184c708fe120c01a83c707b212ac1e983d5054636e21eac09701e2112491d43d38e6a0b7c07082a301fa36b21aec0650e6a35946db8e0d01da02845218319854611246d0821f05d2360c135c0cd04de00fc0c2c7a52572020a004c26b030a03c46a6818501e2002406f87330e6a0c640f181e506ba4abc1e9838307aa1d4c6f48e0f1c3e0d6c34d475387aa0f4c0c280f106ba4abc18c81e30e661cc439a875317d22fac51f875924f128fe00480df030a03c41ae83831c351d4e18c81e3030a03c41ea835b1bcd0f56004818501e24d046dc43d386ba061407892af1c1a0c642ad818501e2079470a43839b1e380a1aecd5d06334de40c2c00904d6037c3998383030a35248d08d8f23f906161c1826b00124d0492f81c901be019418c818503c2078c0f28cf1254203343d187a7118222743e087eb107221ac51f8d8f0e6628fc8d087270e6235c43d58c99021a06941ad835d192237a46f2866b23e611c4639801507a60f542ca87531b260a4a3d5cd330f5637ba6b8cdb1258a36ec2a98dc0947f349c6da8de30f5704343c8c35b034906163c8818503e20c641c187330e621cd451f87ab1ae2468497c835b17d62fa434c92ba9ae3382c3d68d0f896a4aba3d5ca3f0f22037c0048383030a07c467881ef06324b44135934124be072406980650e6603343d087a3117e23043c687c10fd620e43d58bab2342326408681a506b635846f2927d02d247cc00380809933348c6948d7723e52eae6f1835b175528fe3c880df00120e0c0c281f119e207bc9a09277147d1e4606f8009070606140f88cf103de4d046c78db51bc60d6c3c84185830a475a3d5cd6f1bde343c1ad82a5034a004414845598e661cc46d88d5b0cd236ec6e087590b6607e49888a3c830b00241c192a104d64d0492f81c901be01940c292a7109a07b440f8cf106431eac0664319870609ac004934124be072406f80db01ae0194399832103c2078c0f2928119e249ec95080cd0f461e9c460889d0f821fac41c881b249635c48d092e325da0d6c39385891932383c64a85590eb245a418c8392993316241ad87270e621cd4335855b0aba35dc5f88295052e11bc64c87551b854bb6696855b1a514b8e70f855b23ed35c69a0927b06b61ccc7058e050ab61d646ff839309060c546b8524b84d600249a0925f01be0e0c19081e319e2072403281e5254203343d088bf1086035c3998d8f1c12381470184530ab613649258dfe9a1334cc25d8d2899e333c417282e71bc6363c6f74cf1a68236c46da8d8f23150c8668481ef034633c4065879125c60c846b752e380124d041c19277019606840d192d104d6497c0e481b5036e4aec25a84bb255e34a46828ce5262647ec6c182a504260a443f688af0f62489295dd1f7095e386a93bd2c5097637023c8c38325a209ac004934124be037c03287310d56363c7048d631a4e36d47018453036e05a45d58ce30fda4c4c457935b0f2133c668481ef03e200249a092bb19e234668c5927699e334240f881ef2576068c1c192d104d600249a0925f0392034c06b80650e6603343d187a5118222bc3e087eb10721ec451f8bab234233c46b7935d1aca35dc335846f052a121405582a50172335a678c1a1034607bc968826b00124d0492f81c9036a06dc9128cf119a24c4c68c4bab9ac606d40db8d0319c64c4c8fd8bab1b0128fe13580092682497c0e492d11ab6347451f931326e94aee1c192d104d600249a0925f0392037c39886ab1b1e358c6938db51bc606dc1728ce326264d6c9298d809a1334248eb92a7a5a2002413581f3075e)))) (q (q (ReplayFast.packedGroup 6 0x1b5439883d280f7068407880e501de03040ce806519b238346e48ce7079a4d2c6dc835b0cd6086c4608829084e1cd403d8a7c84371f043f5883904350686399819d0e6200240d084c50bb21cf469086b6a4f3113c26b4d2181461ccc24183d9005211fc39e80e101fa45aa0d0c19d03424b8c938819d03424b8c25785151c050a5636e86d50e624a820d0c1a105ca07540ce809700ca03343d188c10f821fac41c82951a42086c938c5151bfd348614a81a105ca025c0ea8065019a1e8445f8843033a1eb4704915b1b8a34846478dff0a4e34a28adc7330e6200242ec85db1b85382628a8e0a9b870e0c6c784dd08a63822690c733033a1cc400487ad0bb2176c0d082e5012e075403280cd0f4623043f587a1117e210c1ad85a51b8a085c14b8467191e45d464ad29d1a55323e0ea8097252929b603287310d56186c6e18e188f5b13242668e0a852b0684172809703aa019406687a5115e20ac3d188c110721fac3e0835b033a169439387ad043632543aa8295084d1d562248e0c852b1fac04b8015079e0a5c2c4866122b5086e1ad82e503aa025c39387310e6a15742aa8d770cd611bc14b89bb052a2fc424286830426086c10c82a50eaa02ac8ab8c89191e015c05d47ad83420b9404b81d500ca03343d088bf1086067400487330e621eb470984cd0bb238342ed8a6c8f5b0684172809703aa019406687a5115e20ac3d188c10fd61f040ce8d770f5a343e032873119b210bc30d86ab1c3533662668e1a8f5b019466c41a1833a068423187ad24e232446908d0f23ed49c623192c5096236e2699d27119b91eb639984c50146120c01a873505461ccc3988009098a17642ed80a309060f641e3847f090a118c9628db31a66111441388bf1086135c6dc41a18f5a068425a84bb1c1906863d682ed03aa067404b8065019a1e94457882b03424d046db8dc724ef14546da4dc7a6820f34699c0651b723366224842683431eb417681d5033a290c0d08cd9033a075404b8d331b8b14546cf4d3385da019406680a10e6a0a7c15285150f4222fc3fc82ed1b8a09cc17a4cd985da025c0ea8065019a1e9445787df1056109466c8da1254a371c1398259002a10ba66cc09700ca03343d288af10560f3466c84270892368a66cc3cd00ca03343d288af105649e20d0c0a1012e0194066819d0e6a4cf49a5829f05460a9410781a10a2a37fc3d188c10eee1e8445f8799012e01946c08ce3007e49da0d0c09700ca03343d188c10eee336401f8d331b420f340d04d3380ca189c137820299b31e8c4608777012e01946c18cd9079a00ec0d04a4385da025c0ea8065019a1e94457882b1b6e36445218db50a4e4b62521c06525091eb60ce92bb07021b8436a87351b82384c0508a431b564bf43d684690a4e0d34699831d03462eb297ecdc10142290c6d583810372075404b8065019a1e94457882b25fa382c29392951a654bf61e692fd0892386a97ec065084d28ee3d288af0fbe1e8445f878d1b8202845218dab070206e400480650e6a28ec1378211263a0a8c12b8163004e00c418a831d02c234ca95dc1d5012e00243998731099a17642ed92a72682363c6da92fb257636fc413844b117e210c26e8db8a43f0c7490f52fba5c637fc97cc4af1c054b8e25b84b11c194b6694a8d1ca5771cc4266806506320f346bf842ea54f1cc426686dd0daa4a8635585150c854a56086927d863a499a8b1d27d012e07541ad873323424a5470f8e05097e0b9c03280cd0f4222fc3d288af10564a8403887a7113a206c3d188c10fd6210c70a9163147e186c1328269041e0c5414b86930725458e0518733078e458a950ce1f1c0a12fc0328da50c4e10b294ac733234238142248e14a4fb03c470a52798c4e10ba93bcdcb08ca0682931cde724970ebc6eb523b8c4e368a8fec0ed01de03c46f38dc90766359a8b4c3af1ba535c66b88482a2c712046fcc48509b1372e01d80ac97db227440d838e86bb0eec6ea426b9c1a1cfc39887350bd635942ee8bec833b475c399835d033a028c8d084c708fe120c7028485078e0f646fc844504d6385264cd2b90fd909ae25880f10e621aac30d84d922c628fa0cec35d1c1e385425780f100120194398873504d606746dd8c99018e075493181cb1bd235a41d483b3062a0cf46e58da50eeb09cc3ba4c998e621aac30d835d1c1e12bc07880970012019439a8d5d1bd20ea464c87731c0a363c6d28e1d05c6085c6e1c27704051dce2578065079a1dca6aec7310d56186c25780f1012e019417280cd0f461e9446088af0f821fac41587df1aee28fc7028d8f1b4a370c70e4a3f80ca1dce2248428833b0d7470a80f1012e002403287350142290c14f82a31b4a0a94013821f01c23624180826f1b960b740ce920284d70d747078e1501b203542658e05079a11241358de90ee636ec51f8d5d24c51dd63ba9206947f11241ae8e0f01e2068c04b8065147e0b6c8cb8dca947f12bc51f4c99862a383c25780f1012e0194415882d115e22743d287b3019a0b6c1718dcb1b4a0ecc19e8d6919ee4bb23b9c7351c2a03c404b806514860a8c6d2820f043e3624137803f01061e3445f87730343068400b426b86ba132c702844901aa036425780f10346025c03281d504d636ec1728a3f819a1e843d188bf1182210c3f584d9090a119c2438489052a) (q (ReplayFast.packedGroup 6 0x20c42d7831900121ccc39881a10bb20a542ed921108924b643d54cdb9052306e46088388b5f0c642d78831895a12c425a84af052a47da2d7c3190b5e0a540dc8515106129ae05080e090630a5404b81d500ca03343d288af10561eac6cf8c8f0a32349a3d6c0a308fd1eae032844910611e661ad89ac8b5f075418c809700ca132426684c5037203343d288af105616bc6cf92bb1b4116be04b81d500ca03343d188c110721fac3d088bf0f32131426480d900f61cd42d784490f5a37fc67a847108da19ac0038ce28b5f025c0ea8065019a1e8c46088390fd61f043d088bf0f1a133426484c500f616bc6ff8cf519b611b22d7c09703aa019406687a5115e20ac3d188c10f8201ec2d7835b19ca06922d7c09703aa019406687a5115e20ac51d8a430c4e4cf43bd877304de360a18cc097063233bc2d985af1bd236746f181d700e6475c00487310d564d3c30d8ded1b62114c1718ddc8b671ccc25984af14d516be0ea8cef063201ec04b800900ca1ccc3988ced037203343d3889d10d627bc03985af1b4a36ac3ac89f10b6617746ac8695820603822d7c7332342025c0ea8065019a1e8c460883900f61cc439a86950b5e306c1ad8beb19d2075404b807b0f4623043e0851d0f55306e3d3889d10d61e8c460883903aa01ec04b8df3147516be21f8073012e075403280cd0f4e227443587a5115e1f7c3d188c10f8201ec3998731078e004c00a843d034a186c1ad825f0406323c51d838500fa09bc9328a3d0b5e060c69646958e6646843d188c1107201ec04b87310e6a363460d835b17d61a54674d1f31bf91a5634a83bb1bbd306e39991a100e61e8c460883900f6025c0048731147633a43ac8c1b269e4b142368459090e36ca6c6c7a311821f043d088bf10861e340ea92a493df1ccc39887351c0a382c3ac8beb13de0d6c9a78db499db01ec00487330e621cd410d86ab00e6468430d934f1b1a33b46d48d9108a60d6c21b8bd299db075403d809700120194399873505d203343d188c1107237742298e111b7e11b4244835b19da26b407e80e09bbb019406687a1117e210c99182771c3a377497583bb1ad94c8e03280cd0f4222fc3c68083000a080a6c6c1d5012e01940038d8d1b4a36a42298d9126460b94066534f8e6a028414f934386020382991c00900ca1e8445f878d1086020426e92eb02c6176c6ac929d820608326c6c01503aa025c03282e9019a080c3d1827704de23047088d8d0f821fac6bb936899df0c646778de30996475a6fec7591c1d37ce39f87330e621cf467487590b66134c2368c45258a4d2c2534ce99c1e36ec236934b091233a2677c31900ca01ec6f984ad012e07540dc80cd19de4a743d3889d10d637f40ea84ad191e499428e8d2c99df1e8c46087eb0f82075404b91f7147635dc6774dfd83aa12b46d292651b5533be3d188c1107212b406a80d900f6025c8fb846d090a121c2448dfd19de016405a52a580f6025c03280070026020404181a504de0d6c2d783bb26c607e426e529d80f61ccc39887351c0a367c705875917d60d6c6da933d1b0209bc5524df383aa12b406c80970e6a131c2658dff1b3e0ba406687a10f4622fc46087990f821fac41c8cf508da001c6bb8ce39b6a4d2c14f8ce3054a02b267ac2e901aa036404b8485090e12246f98ce3269601646da8cf5016d336e0ea809700ca001c6bb80831b6a09bc99e8d808633025c03284250962112418c821b03724a746f481d719b54a762128319043606e422484b1012e01940ea8cdb819a1e94457882b10611a5639f85eb00f61ccc39a8e1f1ade28ec2ee869490631094213842d078e0f3498892a51c250c6618c8de91b3a075c8eb84b100f6025c03284c71bca0f3441887730c4637b2418c8291056230445788390f4a11b4066848905c6133e670934b1b610c662588425012e01940ea83190372133c06687a5115e20ac3d188c10f821e8445f88430f1a075406a80d9089212c403d8097001201943998427085a0f1c0038013090202040d2848502c60d6c26b8a3b0bb607e4313820d1ab10c6626381d501b21124258809700ca1cd48fe80cd05ca0ba418c8d91079a4d2c14f842719b60a9441884892646372a931c489188147f603287a30f4a230445787c110560674213466983aa036404b87350062041c08982a3034a0d6c334419d83aa01ec04b8013079a06941ad831880f701ec8fe807b253a498c0ce9169a3ae1cf46c78de322d21ada0cec19d23ad4cc639886e10daa1cd41d483af0a320d220cec19d253a0a52931d26325a14c861e383cd26223832931c07b2642498a955c1990e621cd40e592ab1ac24cae19e83a8a6430024399819d0e624a742ec85db00ca11248eb92fd89621cc4355861b25f94c7e1d98de6a47712fc212806524760f1c1e69311254a1d5421653118e664c060518482a47712fc032923b085d4bf696c842ca5c7086c8eb52d9904e22fc42184dca577112403283cd084d4abe39a8db725430bfc14f529d833a068626691d680f7067400481a101c603bc07280f11b920f4c1ad8ce7013a01ec94a9285255e4a541c085a50dc21b5439a8e0d253a32546d1834d063a0a545d6866b1c354a562648e0280f706740d080ed01e20024399873100f617642f38d66a50b01c4070407b833a131403d43d399ce4d2c6dc421b8dba) (ReplayFast.packedGroup 6 0x38547068d210bb1120e25687330e6212c425a84af0b6647dc2ec8d8f1a4237fa0cec1a10012067424181d5263e4aaa241c19d03424d0400487310e6a120c34d83b307520c5419e879107070e0c8eb4791812e01946dc879105ce03343d288af0f6201946b38cf71a551a6e241819d03424d0403d869b0706379c66f8db90f56386a34dd2950eaa36e43c88de70d361eae39987310e6a0d6c3ac8bea8f23386c3aac4cb1c05120e0ce924b033a06849a0807b012e002403287330e62120c51d8d19019a1e8c3d288c1115e20e44158de70f561e4464a85d91a4229b43aa83cd18de343a3d5c09700ca06849a0819d090628ec68c87ab019928ee03287310d5636e430d8de726423864172844b251d120e0ce81a12682025c03284830fa234640668de70f46230441c819d0fa206849a0807b012e2f1464a84c519b231bc70647d1899a3852241c19d03424d0403d8065090634646f3809700ca03340ce87ab80f61ccc398873514760d6c5f587591c35120e04b87330e4e1cc439a84c71c1a379c64b8db9079a0b941ad80cd17d22fac3d186670cda1d5c46087c110721eac0d2419d834201c403d80090e661cd43e8819d03aa4aac08180e1033626b20cec7d1034206741c0848322d11a562ee89e8890706743e8848323ae0ebc6498dd88907067421281a100121cc439a83a9067a1b5436f85a50a5106763e881a1012e01940ce8cf1019a1e8445f884309061a548eb4cdfa68201ec00487330e621cd434d85d91c12348493b835b17d219ac938469b8e661cd47028dbb1c3e46841ad869b1c1d1a566c7915b1c09120e04b80650fa206840ce8cf1019a1e8445f884323ae1f440d0934100e201ec00487330e6a363c6e18de31b6a17741ad8d63135a1a520cec7d1033a120c8eb47918f4a22bc41587a3118220e43e081a1268201ec04b800900ca1ccc3988c950bb234842138a6d00261e4264ac07b012e387c6dd916318de383a241c449084a06849a08c93090637a2649c4490012019439987310bb2176c97e448380f601d439987351b7635741ad84831c1d06760ce91d699170d6c2ee8d5a833b11243e881a1268201c403d80970012019439f87330e7a06741c38d610206038404e80a319c2129c6f28bdf891227521c3c5a5037234c20cec1a10fa21cc4355861b268201c403d809700120194399873517be040c07080a3135a27c40ce838701992f7e2d28449084a01ec04b806500ea1cfc39987350bd62f7c2d78d5b019a0d6c0ce8483935a2f4c23f8483080211825efc7330bba4bac4f48dcc8fa31f441d78bdf23ae132c6e94bdf97be475a637c3cd23e52f7e36f87d103420024398873507520cf436a8425099a14a23e8c7d123ad2f169a08dbb098a29b63d288af10564d046e38db694771e9c44e886b00f6499451d47d183424d0403d809700ca1ccc39387310e6a133426384cb0fb21f446f18c931b6a38146ff835b05ca2fa45f580cd0cce19b43ab87a311821f043f58839034a35dc3d5c7ab08d91f660ea81d71bd11f4604b80650fb203343e88a6d05ca3742536c1a126821f446d741b98e7e07d42ee85eb03711f663e884c7089247f46e847d1899613340d080710daa1b7c3528269066614a22d7cd6105ca356a0dcc7330e621cd45f18c6b18ce0a341c38db0833b1e94457882b0f4623043e08773147e06746f241a180121b8436a87310e6a06841d483af069206e425687d123ae086c29385ae8fa312c499885b28373068492581b9034200241d9807b0e7e1ccc99885eb0fa235646d285dd13d22f7a3e8c3b30fb2002439883af070201ec36687330daa1c9c3e88bdf0e4a27c448e89ed04ee47923e8ca4300121cc439a83a9062a0ecc39f85eb0fa2465a521c3af0766357a3e8c09700ca0bac06687a1117e210c3e8807b0e661cc42ee8c6b18ce07fc34989ef00fa4baa0dcd1d703420ebc0dc8dd693df49ac06641b983420ecc26687d909960ebc0dc8dd28fb3075c0e58d68837306841d78d9b099a06841d781b91bb11a6617192068373068426380d9075e025c0dc82e30fb237541e686990ee51f6639a862305fe0a7c6df4699875e01ec04b8829118220e423684891b5e4d2c66f41b988920024398873507520c5403280cd0f421e9445f88af108620ac3ef81b9147e005412f41b98766188c9758d6c834306846f381a100f6002439986e10daa1cc40dc84ad0fb20a544f78e032342149c1a68d091c364acc18e8bc70d322f124f7c4bf1c351f6625687330b5e4dcc70f84bf097633f44f745af895a1ccc10d91a1191638520dcc1d50342025c03285af0fb20a540dc80cd0f4a22bc4158e1b247637142d781a10fb2075404b8065052a06e406687a5115e20ac70d923b0b4a323c64a47d980f61ccc36e86d50e6a036426484cd098a336494a8da31c1a191c3138c6f0cd64a8452145af83aa025c03281a10b5e1f640dc80cd0f4e22744358e1b1c2a075403d92648fb3002410d8073269e368c6dc82e9042e29b22d7c1d5034201ec04b80650e661cc439a80d90b5e06e406687a1117e1f6470a8da31c361d645f5835b1b720f4c99e82a3053e00ec6c3820f054a09bc11a483197d6069423686670cda1d5c3d5c5950222043c8ab45af83aa068404b8065098e132c7068da31c060f3417480cd0f4a22bc415842f0633188c70c41a18632))) (q (ReplayFast.packedGroup 6 0x32c414a925f099a132c34a80cd0eeb03ac66e869b809a4b1a34acdb71b6a0f3469f8dbb0ab612bc0048cb124be1e8c460883908da121c2448db319ba014c96345b39b72002465881011a7e36dc03782950e7e1ccc6ad80f500f64a9c07085eb1b76156c34a4295852a0b941718d9c852b16cc6d8407b89964a2c26684ad24be03343d087a30f4a1e9c45f88c1115e227442187c10fbe206c14a807a8cd30a441c4c011042e06946d0855b1b490a5626680d500de00243a083bf052a0c541c4866919490e2606a806f00120e2465c866982fe022400e81608713060c06a806f0012058400e866901124b7a14ac741077e132c94584cd095a0354037800907124bbc6528d3b1a9a353c14a8d488713132c94584cd095a03540378009197236746f38de91bc60a560bf8009042e097c3118d6d25d6331c21f809080f71e9c44e886b095a36dc69f8db91b76356c2ad80778bba16c2004c29500f623fc14a869b071202f4063807b00ee002403287310e6a34ec6a082730eea028490b82a3054a0ea410792488eeb01dc1c480bd018e01ec00487310e6a1dd469f4783899a086a1c4c0092416002403d87dd052a1e0c34d80771a76350416e838923ad1e0e004920b00f61e0c47fc0090fbb1cc439a83a9065e01dc6a1478398de1e0a3d9d23f075e0d223c1c0090f06482c03d80771a760b749144783852a1a6c03b8d411a9634ec3c184af1a991e0e13980771a96026c03d800900ca1cc439a80cd249e1e9469f88af0fbe4a8c1d4469b80f601dc00486e10daa1cc439a83a9075e4c141a4446b80ca11ac066447f895a12dc6c78de288d701943d288af0f622f121c4c733234201dc0048065098e3244988803307b2476c6a38d411a9234ec69f8041088a03bc13980830f1a22fc3ee8389250d01ee03d92d086330f3491c42958012482a03dc07b23ad051e6e086271b2101ee03b8009063201dc004846b00f60a5403b83d3028e01ec004821b00e646d21e9c73f0e661cf404f809d014633542538bdf1a95051e0388009236901ee03b86d50dbe133426583d300f6051c6a643d380ee13343a984cb095a037406c8c6f0012019439987351356352404c82e5048e06cc0668d27020e04543d28d03115e059c3d8814517ce0c746cf407b80ee133426584c70daa1b7c03d8d4b028f091c294407b87a64d0403b84cd0ea612b406e80d918de002403287330e6a11fc12381b30062041c08a82650c361dcc03d882d05ca227468e8cff0f66051a23fc3d3268201dc2668753095a035406c8c6f1a7e0b9434d8485090e12246a38cd500b20bfc05b43d380ee13343a984c7095a036463780090e661cd41e98da11476352c174809914d90f4e03b84cd0ea612b406c80090e661cd41e981b300620a8c23f82e50b670ba46c8447f879a026c2248c6f00ca48e21e9c077099a1d4c2568c6f1a760ba403d83898c46354214ac07700120a5418cd20b1a890a5603b800908d631bc18c8077001211fc14a8d8f2416352214ac73118de0c64355861b07a60b94141807711fe019439f87330e7a1cd410d91a1052a027c04e8d3b1a96354425384af08ce09dc4d489dd0712347a14ac73318de0c6410d91a100e611fc39886ab0c360f4c172809900ee0024032829501c21d4c2d98103019a1e8445f88430f06368470884531bb91e0e637807711fe119c8ba84d908a638742ee8d6c88ff1cc463783190d56186c1e982e5013201dc0328733096211246498753019a1e0c3d087a5117e22bc421882b1b5a13646a78e0f090a027c23f4c6f80ee0024078846ba416353218cc077099a1d4c26584c7095a037406c83d305ca026400480650e661cd406687a5115e1ec418c8be708d6353412381b31a56041c08a81471a0d2f9e03b800900ca1ccc39a8d49048e06cc6938031020e04546818167178b37dc0a2446b80ee002403287330e6a1e0c6a58247036634a40838115028e341218cc3d301320b9403b84cd0ea612b403280cd0f4623043bb84cb098e03642358bc51b460c64706446b813201dc47f800900ca1ccc39a8d491b3e37fc0d9821708d6041c08a8017007a340a5e2c077099a1d4c26384ad01b2002439987350f06352c6d08a6d848e06cc694810724f90f4e03b800907a64d049058d3e948748f43c643d387a601dc00487311486086c3558073084a186c9a792c51b7236446df809b095e0ba422985150ea63772521c3d300ee036426384cd0996290c4d58a3b0ea60ba418c43d381ca03c41e94319813612b403280cd0f4a22bc415878306324a0a4d5c07700121ccc39a8d49135636d2521c07700121ccc39a8d3b1356364251dc07700121ccc39a8d4b1b6e26ae93f81b28f0701dc47f84670d351d4e0ec81dd1a5a091c6a7469b81361124032819d819a1d4c3d0407b80ca026c3c1877280ef067407780f11b9201dc0ce80ed148501de004807b033a03bc07280f100ee1ccc39a8dc91bce386c1e9835b0f562fa470a866b1c1a131434d4791a48620a203bc19d01e2039407780e300f6002439987351b92379c67383d306b602744d580e1099a132c53c819d01e203b46b3807b0e661cd403b931714611d563aa87330e6a368c18c86a517cd1dd61d48315090701943ba438380ba47a20d0c35b063a2ea20ced2d1001206840ce84ad09060e0c24184ad096e12f434dc7330e62) (q (ReplayFast.packedGroup 6 0x1cfc36686dd0e7a1cd46f38ded046e0a0c99e934b0546133c6be8613094e007c2448271011a2a4c22d86031bc108de0b98de51bce12bc03d80df0e621aac30d8ded1b3a4a240348009197207ec04b81c9052a08dc0f28389040609c46be8051086e459a11bc29502e608dc03d80df0e621aac30d8ded1bce36746f28009197207ec0f9838719c2068602680d301b6035c39f873d03410e1e257928900d2002465c80970392034c06d80eb040609c40dd8dd1031e49d211bc1731bca379c257807b1bda07ec2128097027e07840f782371ac20e249408a2d1b3a01a40048cb90392034c06d8387087e11348f38de087a7002466492df198632a43d58cb1269606dc64d417382e6475a087c55b0f56043a135c7590bba31aa0b9c1fb00f6072406f80d70e621aac30d81731b42147469492af063a04341748069042e09aa0b9c07b01ae1cd495086e10daa05cc1a6807b03f6025c06980db01ae002439f873d052a0f4c0f285b30cda0d6c2348caf009a06860d080b488d3079406f87310d56034c06d800908d20c74651804d086e0232234c21700d2037c39886ab0c36072439f87330e7a1cd43348bad1752097c25084690fc6016443687a9019a154c22d91668cdb07946dc8d5b1b22347425780f5191d16ce39f873d094e34cc1ad86690b660c7499a45b3a65234521e9c6e10daa05cc1a681fb084a01ec0f983d305fe49821e9c73f0e7a19b425383d306b619a418e87d287a71ccc6dc8d9119ba49ec244831d177d05ce03d80d301b6035c39a81e107a64d2c151801f0b6602240b992be8b67002464d81b719510f4e03d81ef03c207ec21285b307a61c9c1ad869b01a6036c0aa920e8e4f1cfc2f587330e621cd46dc8d5b24f636ec2ee8bc318d60e145f143d383de1cfc0f080df0e621aac21280d301b61cf425383d306b61a6c0aa843701211a6e39f85eb00121ccc39a92df1986330465486958bba2f8a334c7330e6a2eb45d48467174d16ce0af807a87a71cfc2f587331b72356c66e927b1b76177493141fb80f6037c971407ba3ae1cd403d80a10546002436a86df07a6035426684cb03f616cc65241fb80f60f4c26584cd01aa1cd405082a300121b5436f81fb197216ce334852887a71cd405082a3004e4d3a0fdc09707a601ec0508735053e0a94151934b267a4a2c10d92fb01aa16cc33481fa8cdb1cf439f84a70e661cc439a92ed1a5633442448bdb188a0e145df45b3801216cc65f46698062009c37086d50cd20d140c081608cd3009c00f92bc8b6700246578cc1195a326c1748045091203ac2acd297015901ee03d91d707a715646a281d90ea60f4c688455983aa074c3ec8d2307a7149c3c1435d809e013495f426b9b9e097a03dc07b23ad0686250845b011901ee37086d500f60d34004873f0e7a06849668d451a96329469d8d111a9a01b4080831d03f6132c070809d04d60f4a0d0c07b06ba07ec03984250996145437086d5069a1cfc399873d03420404070809d094e15646f292811bce2f7c67045598e661cd41ad898f135a26ec4d492ed08ce0c746d041a18dc21b541a680090e661cd46578ca319724b7c0d0435d8dc21b541a680090e7e1ccc39e8cb11b6236dc6c88d1d00da040418e81fb0996038404e89a3133209ae2538467132907ee36a86df0f0614a2087ce1f0e7e17ac0878e1a828f47e4966407b80f6475a088c75904d5043e399873506b61eac5f185dd1add01ee0a3806f00121cc403d8103021e086c35580e10a4e006c0fd8111194907ee081806f02f21f72088c0090e661cd496f87991971043e03d806f00121b8436a810f194a05e41dd834503f60582087c4cd00f60d7408783bb1bb1043e265928b095a01ec0a3829524be156c08788c10f4620a443380cd022216c42ed917283f7007497041118ab6132c94584ad0012330465e83cd0ab216c2087c55b099612b4037883903f605e40878de71bc60f3423684890d363382087c4ad099a07ec41c87eb0f82156c08187330e4e1cc439a835b1aee1d543348beb17d2069423682a50cfa1d5c3368111021e165424492571912455a0fdc8390fd61f042ad80090e661c9c3988735195e32e4643821706b635dc418829680f701bc14a80090e7e1cf40fd92cd1a9632946a68d37020203d403d821b01c2149c04e83d30bd6353c25384670bba275a0fdc1fb0a3a086a0fdc147052a497c25684cd099601ec1c481fd03f635a407a87d083fb383407a8d6483f70d6c2a9928b0e7e17ac39987350ab607ec5f188c11052060451881fd1ac6359c1e6855989aa109a1c4cde701ea35820fdc8390fd61f042ad87330e4e1cc439a835b1aee2fac1c4829117c60a5c0d2846d0eae19f43368111021e16540fd8c8d22ad154e0048ca901ea33020a3c06f052a497c0048cb11b6e364403485b31b8212ec2ac8179028e1a5406641479b6e370425d8d9100d21e943d388af113a20ac4358553028e36ea2a9cdb71b8212ec2a98d3e8d2b1dd46dc45599b6e16cc6e084bb1b2201a469f829524be356c2ac869491ff05cc04445599b8212ec6c880690f4a22bc4158559028f149c6da83cd028e10ba2acc7a7113a21ac6e084bb1b76156c2ac4695819a03d46dc45538aa636c22d9c0091962040403787310b6605e434a821b0d56038400d87dd886e022a34acdb71b7212bc6c880690012) (ReplayFast.packedGroup 6 0x47d48f8808d23ae013403d87310e6a0ea406f80d723e21cfc39e821b08b60bfc0c740cd811201ec1d983af0e621cd41d48147257e062c939408980f61b8436a80cd245e0d240d98101029e0284148801f02ae02220a7c1b300f61b5437080cd0692053c1d981010711053e080807b0daa1b841a4922f24ae01ec0f68101013a038402686e10dba1b7c16292c7011a08bc0a78037016a10c420083e8871348bc14a92be870f01448d14295809e23fa0d9c147019b0ebc03dc07b25e61d0406683c0821f04240b28144819b01ec979810f00f603346e880091972489c1c340cd8e820efc087807100f6066406681af04c6007c01891db01a60a54087934100f6002465f8cb1036619ac66440cd819a01ec913810f070f01c40808295832a0222135c03308410336087807b001232fc0d98cc900124d0465884bb05ca091c65180671952073c04d8553019a1e9c44e881b05ca002465481cf062a0e443ac8cc303d6482a0d9c0091952073c04d934100e2027c39987310e6a1554135861b0d56099406f803103650a4639a82a2821f01ec979810e828f002465b410f80f6043c6f2809f0e661cd498680091972489c03681010112026c6b08199260e07341238147052a379c1c484af019a1e9445787b11ba2058c0e6800919720624680418f894202da087c07b048e1b8436a834d0e820efc0878195020201b404f87330e6a4c520a3c06700d2346a087c199035e091c04f80090e661cc439a8caf197e32a4651806905d2026c0e7831d021e332425d866b19624bdc99e934b05460a946568c9b0062039c022855923b6119c0f58bc70eb2330a087c09b00d2002439a8cc10aa612bc06687a5115e1f7c087825f041e085c1518cb0821f0024398861b0d56132c6638623197901ee03d9341021e352c0a385551a9201ac25b8291260635046a28d430012329407f93411a7e0b9492f8071031e05cc0448d39003a00e40268053054e07f466a8d471a2203a424581d90ab10a460878d4b00f64d040a385551a920f3425b8d451a7e0b940048ca524be35346a88447070e0a4469b438780d61cc40e780f5019a1e843d288bf115e210c41584290c361aac26692eb1a9d07f603881e106660582087d2d100f6043c0fe82918776040c03886e10daa0a4400f801b04c609941a392db06bb07840704291820601c40c8808883fb00241dd8cb6821f1d041e091d7021e01ec03880090e6213342aa86ab0c3607f465c8de508fe379c1c48de31bda040403583cd088e10a441388bf10861364243835d1bc107f603d8731021e1334355861b0aaa4d0492f81d5052236dc70681fd1bfe3844172806b0962111c692435d80a6117c046429180f615541e9934124be1cc408784cd0d56186c0ea826b0e821b3436e873d077e0bfc234861305220d6c1c3835d099e15746b380eb19ad157607a80e719cd133e080925687a712dc97c43878e6a01ac48989b3126608cc6c0435d85ca04040ea8071019a1e8c3d287a7118222bc44e87c10fd620ac40d8d7725de0c54131801f005a0234942843f08522eaa148c1010aaa4d040388d5b1b724bec6df8db501ea111c03583cd0852209c45f884309b212242d98cdc84d700246588553198232f466382e5095e01ac1e681b9888e4a3a087c07b2682497c3ec810f1bca37a42ad91d71bd212e46b093410aaa379c1c48de3037217740358111819a1e9c44e886b0b61043e03d9341021e383c6db835b04d60444709426b801232fc08080710daa1b7c2aa852903020d74044410f80f60a441e987d92682497c3a083bf08d2043c1358d6901ea12bc1c3410f9c2a043c6dc43878e7e17ac8c58735099e09ac70f8dbb06b619ac10989b9052f4b2414b426b8e7e17ac39987310ab6043c6e0826b1ab50a4603d9341070e4d042d7866d0aaa15743a083bf0cd20a422d7c2e50b5e36ec6dc855b037119b625684b7252519a608080710cd2359c07385b319cd19a6080807101ea03ac66b85b3832a483a2aec73f0bd61cd40358db51c0a380c6b1835b0bba26ba2aac4cb1b1d0a463a083bf08d21f649a0925f0d9a1ccc36e873d0e6a03343d188c10fd6184c2aa8e151b72361c2ad835b04262f9453c82330521155636e86cd0e7a184c06687a7113a206c3d288af10561e8c46087eb0f821e8445f88430e7e17ac9a087330e6a133c2ae855b0aaa29e46458a9e8abb4d040388dbb1c3a0d6c6bb92050c3618e470284470851155639987350ab615541ad8213052208cc5f245558e66356c6df85dd25d6196463244cf8e661cd46ba8d891aae0d6c2ad869488d301c402891a3069e47aa1c3c00919620d6c34d429f80da014404642378aba15548ab41fb81421d0439e873524820a7a0d0c7a7019901ee03d92d082e701448b8407b8e6a01ec06b81c902e635146a58d3b013601a417481a1028e354c99e934b053e12ec69c8cd5054a01140fd855901d635320fdc4891a99068669d82e900d2352c04d81c901be035c39887350d5635446a6861b095e068499e934b054634e466a820f04e207ea0d0cd4b1a9a12bc06f87310d56186c6a8821b013634ec0048ca5039208dc07581a119a908de69f821705d201a40048ca51a3e033413887a51a8634e4457805123461f7c0bf825f063a34420fdc0eb040505ce8eb81731b3a37940048cb903f601ec06980db01ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf342258cdd88523366521808299af019c44e918902990e3616f838c99ab1bcc1214cd1808203bc13f84510105332602084450852331e52180809987013405a4179823605e2660c025035932fe2e58cbd89de15da65dc1e7023606aa65cc5710f5132de387876a9967076418e8144996313bc2cb85b90aed32be0ef81aa995b03ac023848d015932a60d59209024615da652c6ad0e9d18d631786350dd1328e08192e500aa0b2405a813d0b421bd464a4c9f87c60f843744c9ba69a109a14bc09905ca0d6c14b4c97a436096264ac3b90e9d324e3538768992311740454c8f8966042a646c0fd24b5322e1da874e99131c3c2e1876c9183016c4604c87837a3d32637c1011753013c5d44c6b8b061f621aec06f06b931962a881a4988b0e5c0704beb83e245e25f3c3c9084d2f9602f841a97c70f7420f4bdf84b200542144bdb91fe01fa3bec45f011d0b368c3877c85970b34165874e978f202c46148ff91fe1e325e2c3d708352f0e3a586b6977f4cb495a4bad85ba18848cc825897570c440994ba9831249125d3c5a10e9d1a6690d8698953f4ae40414a6d899628fe1eb843c947701449224a318c4628b61e4842893df1c3c3b449b9822605824d9c1d3021a4ad2169c4cb01c10b3e169874b059d26be9608846935b461c95a49aba306182a499c85b0abd244e92c87d091ff496444748d387ae107a179c7950ffe0bca10dc099054e084c10d43dd87ba0f6c37448cf80ae0b3424f80b6919b075c08548cb80fe48743e847db8e1e170c3b44235846a1f6c3f648c9809e4912463c83f0fc523163f09187029923060898175026522fe0b487d0916f1c5c1a6434b8e2e0d121a1c3430db60d2a457c10d02991fbe3f79365071911ae038846a915b1304956421b85b6086a2acc0950ab1080e0348202915701a44f7475f8e521d7a272c4e52361120e16e84828eff01ac3bf48a9839a494a452c099261d228e0789278914312cc975489f85d2323a44ec4b925052266394929e91271ca48a5489180b6466a087c1cd021d223e0e69224911b12c451f4889812a372a441c72f25cd220602d823c90f31ca48f248778e52471a437c735234d21b6004915c81070194041407f80ca01fa042c065010902060328080810f019404346738e5619ca33ac72b0ce919c639586708cdf1cac33745638e5a158a2afc72d0abd182637686088c171bb4305425780d2095a056c09501590a4e04c8292834b025c0d2442b80d610aa214c06b085111be04d846e884f01ac213442f80d610ba216c06b0859096e034825a84bf01a412f425980d2096212ec06904b90536033814c8293019c0a4414b80ce052a0a2c067028911b604d846c88e3026c23845018dde140227fc6ef09fd11ce04d84728eb71ca43ad435f8e5e0d7a2b2c72d0ac91586396856086cb1cbc1b243638e5e0d8a1b0c72f06c11c86375872089fb1bbc27e475d8e521d72306c6ed0c19181637686048c0f1bb4303429580de0a520fec17b03f921ae45b88a890c722dc4464833916e20ca403c8b7100d1ee645b87b8904322dc44047df918e1f7a3e4c8c70f911de645787788fb722bc3ed410b917e042a40ac82110291fde41087f68f9f20843e747bf90421efa42bc87910ed213643c8862908321e442b483f90f2210241bc879106d1f3643c87cc9073228c44c48359146223a418c8a3107d20ae4518834904f228c441478191a61e02412c8d31125207e4698888903b207c450481b903e21ba40cc81f10992026436889e8ff721b444847f5913a21aa3eac89d0fa91dde46087768fd72304412473b919e1cea3f1c8cd0e751f7e462873a8fbb232c39d47d991921cea364c8ad0d911f4e45586c88f03229436440178f02005a3bec77d002d1de63bc80168eef1ddc00b469980d21a623e8c10d00ce49323e0c0f9009a49123d9c73110111ec605091b28537028414d447b814611ea05dc09d017502de04e80b68c271bcc30947ab80e24532131c07104c511f6051847c8903028c240426780e2099a132c07104c909a6038826885470284151429d81420a72150c0a105411dc639887708edf1cc43b7476b8e621daa1b9c73506e51da639887688edb1cc43b645798e6615e22bdc7330af515f6399857c8aef1ccc2bb443d80e610f20b0c06f02c1022e036808a812301b404840b5813a02d2059c09d016502e604e80b88c231bcc30846198de6186230ac6f30c29185e37986168a1b1bd4286408d80da0232392c6f10e490de639a837886eb1cd41ba43718e6a0dc23d4c09f228906b604f81ac8357027c0d541b1813e06c22bfc7330afd022623180888523028414847a780124ada3d2c05122cd1e8e029916e8f4301c48a047998012330a3c1c00919811dd60048cbe8eaf002465e4755801232ea3a9c00919651c9e0048cb08d37002465746958012327a336c009194919a60048cb88b67002466345af80de07840bd81608abb393c0dd8e3682e3078403781712445155645187f48aa70b7c17c44cf81de4aa223fc37f05a105e603781e102f20582234c469036e06d479444699ebe06ec7e1443181e60bca200c68f09410f4e42184da871307942f3820c848f49bc40c422f8a1204f210dc7fb0525063e2ec84ef0af9053e436881c819b1d341de408980f61b8436a8089048e1eca044c07b01120ebc0a380cd009a) (q (ReplayFast.packedGroup 6 0x6d47aa4cf3813a02847b181b720f1334e051809f0e9e1b4470d857d12d2027404f81a319a633cc0de8d34a157035c0518731075201ea846c09d0142027c0d180ab0f0a3d0c1538f40a0df02ac1198f3c9a43162c37587e30fb2210469050538cfa27627f6d0ab20420c7484c4f8d8a5e3e32193c0a3013e16641934f8d86a6258c7c6894c9f3b32c44cc496391d204ac4b14f8d9f1a254a7c7c4e109fd3e360158353003604cc067924502e2035c04e809f1fda23a429a820d1f1a14e47c781a31c7e05a47ce4f8f923a27a44e481f900fa39027c6cf8d1e2606dc7c74fed86a63854015801b0266035c0678597041a3fb47d380d70752414c4fb4fed805a098c7f65053870a38127f6c0cf0036491448588e903f2380e7da8e4104ee3f226ffc5f10516119c33a49a59e820abc82c4785813a028404f8f3d20a20aa4829432789d615f20bbc01b005a08f20bacd3d063a3e3480581bd1e6505c606b895302ee0c9c0b883a900563e9c38781610a7a26944f683070b12068c1b08813109a05d435e87030ac228042d286a30ed105d64a9832702ee035c01581610a7a2694183817107523e9c3c289ec82e300ac06b816102ea027404f8e0320ca05c46ff417582f605d47024d3d813a027c8208fa1037a3cfa193c38102ee254c01580d702c2146429e851f0eda0c9a5e3c72f0142027c1b28d3d178d335666a82d69eb31a2416a4f4d8cfa0a2c1b286711c1320e44084327934a0e1450341779c12254c06b802b02ee0c9c1c0858102c23d347ac906f1fda45041c28947211a028404f905b02f63e8a7f6c0a3013e068c7f651418dd61cbc4988e1d0e7620541b2908d8516404a837c70f0702410e28c876c9f470274050809f1e82410c0de8fa2a06320e43384e099c1205da809c9a3070a28127f6cfed09de14642bf4fed93e20e144cc4cdf896e337a7e1c5f50dd13d3e00d802d0485345668a86709c131d343a4809d01424ce2193c0d712a605dc70483a91e9e0c9a402c1a313d50c9e7ac8fa70b0204fc375872f0fbe1cec402881506c2068c19389989f4f028c04f8f9989de17342bf4f958e5e1f7a7afc92f0cfa26027a7c17712a63d3c09f830711793d3e3a68749013a028470e93391261382601580d702c238247a6c74d02ea05c41df4e09805638142d78e03813a027c70143278dfa0c9a6f6c72f1bd9381604e809f1c0a38223c2c13f0f0905de4a9802b01ae05840bb81831e9e05f47a64f59860e25327a7c51f0a3238544a9813f13320c1c45e8381070a1db44f848bd8dfa22f2702ce051f7a06ec7ac4e099c12411a7a6c1a31e8f027404f90451e8a06f47d248bd864e1c7c3c4c78911791e160d183610f0a203a70fc02b003604ea70ec67d1345386e015801b0dea04ea70cc5a90ac13856051809f1c2713bc2be4e118f0e13fa707c1bd036a3d3a706c37f05fe0f12693cd270fb1382e6ab84fc9c133e9c0de8f469c0b06d40db8f229c0741947be81bb1fd937fe7be81b7211937f611282649bef4ac4547d21d02892a0654c8a8f07e62a026f9c7290cfa1a4c8ee4ded8cfa0a2c461880b06bd37a6115822d0dd1379e10e82649bcb12dc1e6842f19b611ca6f1c6270859378623e93011bbf166c68d4ddd813612e40854dd984fe43826ebc2e903ba4a426eac1e906da06aa6e9c6ff0eb937460f180e09b9f040c6e6c1e501c1372e15c8dc9843e0a8251dc0ff1475371e028808a9b8b454c38d4dc38be2182a6e0c489090e3c926dfc6eb1b774c648a14cc7998e109a6dcc4cb0ed136de07d8f2a9b6b12c42248cd999b210b26d9c51507c61da4317843c843719ac10d4db180b604e26d6ce2309b136ae42b87e29b5304240868f149b4b019c9154c9999324ba26d1c21725d1368602f80369b3f084c15592e89b3b03fc0c8808a9b2317ec38a86e885fb0bf41bf868f01620b526c7c4bf0c3e10a26b1c4c31ac536367cc85151f2936260e6926d0295361e1b682a09b0719c46c0c38105060dc26bec52b0a66106a6bbc39506120dc26bac385228645248e14d6fa28e1d6a6b6c5ef0c0d35a640f887c9acf195c38d413d822a06aa09bc13d003a04da6b2d1bf0389358e1ef843c9ac31f3c0e24d5f9042225a6aec6850d6d108e342874e8833106401084229ab7016424c8d5987b2106a6abc8410fc5354e2d485830bc5354633c8d049a9f214443f86050d8a13f26a6c4eb0a19352e208850c9a93230c41286729a8f055c6a2c7170a51350e38b83469a831f7441c867487b71b8c309861100be0f6c20d4d3f8822185a69dc6f50e9d34e638b8157068d34de429880e9a6746b438f4d2d8bf200da695c74b0d5d34a604b809b0aca138442f8d2790a613fa692c6f90e3d348e439887510a2348645a84ff0d7a1c7a68fc5f90bee00da68ec4eb0aed346e27785789a330df43a745658b0a159268ac8390fb934463878d0f873234262e6876c9a0f0bfc3594d058136026467e4d038dda1f72680d3190e3d33fe42f88b50e3d33f62f886748acb13842b24cf786da4bd267ac069105e4a349099291001a0962678c09b0976042a1eac09d07a933be00e823c99db1d2c3a684a099d3166c2be4ce78c5620d43e94ce580b202d21c9c35b0725338e3d6930107b245aa670cce303a63382671cce32022076c8374ce383b207540ee901299c3075c0ea903099bf) (ReplayFast.packedGroup 6 0xda135c01d04d5266e02c80ba93333ab486b844521b1263e86590db0cd6438a49fc5f5126b10dc321491d934a043a449c7070e4905c664b8082821f043c49f89bd0dd6263c49a8893123a043c49f89bd131e2454016826302ea24d40b880d7013a264c4d480ab1e763e047b586510cae0c744db89b51efa1a141d489978d461aba4cac6eb0b1e340249fc175055b1c24392410f855a14d408747b38e1a1eca476c3810ed5237e2c586ef0ccb0c1c1c28dec855b0ab4087c10f130d198e1578f6e8acb08cc30642ad8a5e05d406b80cf0056006c156853d041a04d47a381a301ae033c015801b127e14bc29e820d026a27aa232c67b1bfd0b360168262855b05d406b80cf1c2a3e9c29e874d075208341df42879b56178a087c17502e2028c33188ed055a266c3328f9d132e164c70e88df0dd61cbc04e80930142027c0d1873b11861f3c42d85651326265405584651e823ccc0e281c3050e04b409482cd021d264e2cf8d608ccb0c9c4cc81a30142027c4d0905a855b05c40ba866311da1bf43328327055a27a42ce89930d0635848294993864e16744028d6117512016375872f1a010ab6375809d014200b404f858903460c1c397905b1e8a403c156873b102a0d8418e826320ad199633188ed02ea19943758805132627844ce85951ac2274a4cec28b0cfa0c1c6f68bc7070a068c4f38e1b13bd264e145867d060e0274015801b0142164c5e389931ede06dc0dd90891fce082409a4993860e19f41458593178e068c3758ded070a27dc7d389e8900b23b44f989e30cc605d433280a3013a027c2c98d6113b21a0c0558f45100a386c2bd8a0520262672332c1750cc623b44d185970b3e199418386eb051619f42c0872f1bda1cec5e383810fee264c83046658cc623b40ba89a30b3e165c4ec88050cc9268e2c089a30b3627a40d189f3060e19f47d149a382ea275c055809d0142027c7b78f711e891b263648931908213f2488c68320a523b60ba89111262265c1938999034614c447649a18516268a476c5db01ae033c04f8cd311d924c648889310cc526762d2889892631bac2c7872f12621a046dd4993819a02ac17782b292631bf42c786eb0e5e3404051809d0cee1a0c33e905313f6278c2d08411095124462c786630dd61cbc0ba891112621bf438f88b30fbe19f434089fa927b1a443ae49318b1e1bac70e899d0fbe3484459812b0e4223b432a853b132524462c786eb0e5e244449880a10dd61cbc70e89a30e760a2c3fb90f70cb619444c989a10d0a17d430986110462102c15a80ab132924c68a188b31ebe1f7a488c58f0dd61cbc49887df1166450c48849318cfa249a331c1751262387c49e8593060e1bf439786629e873eec7d281b71e413a1e2cb8e1a8ccb028c04e809f1e8a419c24490688cc71bac05180a10e3e22cc3ef8cf312763a1c45389430cc6199487a4e878146027c26f84e119d224fa70fc175005a0c9c49f8263120a24c40b880d70146028404f81a320b6419c807905704a20c744a0906507521a8c836866b1285334e10681f920892efe5df81fe82eb05d46694e05870232226b0c6871ec534f63758d0099e719ec4a14cd3934a24ba5d4c5950b1227524d8c09d00360284016824305ad26961bf809d01420bfc7ac417582ea254a48ec9b10b1e450c45987df0e5626ea449c67d137522067d981b71e3105d60b8809d0142027c4d281751126220469a8e1f064e168448e891b034602ac7a0488180360eec1d891711eee068c48e81931101224e01682a5003608f4449802d04c6028484c8ba9214e09d48564ba9813e028482883bb19e5224e0168263013a02844498ba919a63aa47b4827921920eec0db907e99a70274050826f1f6e38bc1dd81b71d0d2ea6067801b22e22ea469a48938142027c82a827120c5220606b80cf0b32165c70f820d1a691e163758385112505d64d281711f1a261c016826305161e141d783bb0b021cbc37589a31eca05d40938e1f0b42276434180ab1ac21cea0bac09d013e05d47024785851626943a687491f1a261c0168263054a035c66983c107523dc47a187851102268c4938d3d04a227fc35186b09ee30a2c7b2c5810e5e1bac4d188050dfa166c4ec86831a01334e152809d003600b41d88cd306b63dc411e8f6499a70a9400d802d20dd26960b890ab19a626927bbc02d04c6028404f900d20aa416482e8e73063a3dda7dbc26f04da3afa7bbc27312213dc615582a71eed334e1db83b1005a098c4a690b1054a006c016823d013a02847f68fb70de61d3c345895d01563da479b831d1ee126960b882a52156006c016823d134a417c8588cd30d0a3edc67950b185162602830c1a313a9417e4d2905f05164182837cf43047a1e12830c2a5013a006c016809f19a61a1c34289d9124e090483789faa0bf26940168263054a028c04e80a1013e3d04806905520be05dc82882af20b20ebc669905d0d0e418418e84891329269604e80a1013e0ed48a290b1134a3d0e04e809f05560a9c7a150b18756068c8a090b11a6945161d583b5054a006c016823d0f0a068c679914121630d6c7024f659eca0aa485851419c3e41e619389689f6f242c11989749f470a2c5e34f638146027425349eb93d63d561458d349c37028c04f85bd0af534d60508fa31a6a06dc0dd8fb69a6b3e8c04e80a11e3a))) (q (ReplayFast.packedGroup 6 0x3a0c26884d309aa1e64475818d120223c47258721116622ec42888570bbe163c2f145df91b6049c039807100de018c2ef850111e61bd42d0850b20664394784912b207b0eac3a74f09863a0ba46c44eef9d0601b40398eff1e12134426a8eef02c606340c98e4d1d1a01b4039806f1cca073408480711d66369417482dd1dce0ebc7684f0f836a39ea784c06d00e6026c04b8efb1cf615cc6604eef80e63a0c03680db01a23bbc1068e8c9ddf10fc47580731d0601b42a7806f1cca134c780844d1de243247268165120223c432a841111f13a0e2208449088e134426984d5087e23ac06e80db00e201b47878ee120563aec77b90cf207a153c0b18f090bb21abc66087671d06227c777503d91d63c3c0368447089214c42208ef7087e433c81590c91caa04240388ebb01ba036c357899f202e07340b2903d1e120ba42ec87671ddd433e01480190d0e1a1420e4f09888e112403688eb087e110477b90c91caa40ac78780db01a23c2480b8193041943260c6850b0a9d3c260e68551021206d495a8e830f5e15cc60d909f1e11430e06e802920d942be01280190265427e1e6846ca0df074c9164cc181b6330271fc063063a0ba44708d888f33037406d806d0e621ccc2ec87989c5738ac7208e25036e38fa715d06f1c5606ec737506f837a06d4714506d8d0e11f281ecda50a62236a81dcff51db140de039806d1db2111c7704cdd802a001466e502b80e601bc0368e6d088e399280bc07300da3a4c2238e8c91d70ab41a988eb11cd402634286109fff0ff43f5878e8acb1a042b24e4b91ee134c34388f0828704e41068142932301cc4c88449089e3fe24c8c07300da39342208e4a828701bc03689908283050c0a092349feb112422791169f271e3491e842691d71c2c29c88ea9dab1a348c9470b8e1624361a8872491d723ac4aa82ad120e01bc486844900da111c73684411dee01c475d8723005200640138f9320c2090c20f8ea50a1609b472a8ed502ca0eec7494f9380da2434223807108923e4c75d490d80e601c4036890d1d663c04483827104ea3a748368ed0921b058c039807100de114c03e90e9121a40e2787c07300da3c3c89f84531dfd3c3e22484471e1d3f86346874e99930f246644fbb80e601c40368eb3213e09e48674f93929209444bb4991922e2644724806f00da397e0b28e5e932301bc48b806d1d15245e48b816902d63e4a48bcfbb02ce405a475c8eb0a72264448b48c5918a097a7e3ce6902ca39426b7c025003204e24c8c5170e4a0d444c88906922f14bc48b499f81b6034410649178e121c9429c88eb0e1201cc03785290dc601c4321899f1ade058c012801902723f8448b816702d23f1a7f0c06f00da39ac8158e90933f35bc0b1807300da009400c83b106a204e47fa8eff1e1e3f844cf4ff580e6245c0b38ff520123ffc18e899f8c46267a48bc07300de40f481b844b04ee245a815c1651ca53f86037806d1cd60c747764d6f82c601c4037806d004a006475c902b02ce04e47f048eb8a7a23aa477cd6f10e123ae15688ef120623dc391835111d61c04837903b0eb541be03980710d22191447d869311f940ee46b88570b1e1782814c26d1da93fde0b4816b1f2d23be47789069da7112c81d49cb8896401a486c351121a238c012801902d2059c18e852f02723f241d88ff691df41a429e853906a21c14477899180e201b400c80271d42090c11e906113223c2c75b827505fe3b4a4c8c07100de01f44c889cb04a243ac814827f02d243441dd906e91df1c140388019004e23bc4758ea1215e090c858906121d6094447d50b180e601c4225827721cd42be039807100da3bf47858eb70c46196447d90aba0c223e2853c2751d313a1674282751d11428613b827f210142661cc837b0781387670e88e6a1133f3c7ea908584fe390a701c07100da380a7f5cfeb1c8e09dc7ec507f86120d32837c07100da3a3c8428277212d41b600c8027264d3a86038806d20da41bc85082771d4141be038806d04e209f475b506d80e201b478590eb04de430a834c7050e49419e139826f215d41961019063802a10ba830c07300e2417e2fa864299ab1d1c66a505da48a007c131505b8f2620b42248427000e02021c6c1cf0719416616e82028eff1dfc12c505585460a74184905386fa0dca828c21120270bac12c4a9f89ae2a7c423500f809a03e4045477d80a61df2806d18508793fb6265843c9fcf422c1399086857b089415e829c9f6f03547d2c7670d553e8e1ec847a9f3b1c443b545718ae247627c6d1d504c53df62ad81a4915f074c4574f7780ce076c9844f7181f602ca278c4f107ce1ba27b7c2e304bd3da60ec814c997f166c23b8cbe9ecb03e40464f63882e016c30b4f5f841617aa7acc4c707ce11f27a3c7dd107219ba79dc83910c135de1bd8d769e67118c3374e1f944604ac5b84e1d8256257a70dc8b310fe18126ffc5890e5a0c1c0d191b89b771cd41bd874e9ab31a8c386876899a71bec38d4c9789d22f1e38b86e893cf19fc4f34a05809e023a4fdc3f513ef17c430249f38e220e743b649eb89de15dc6b1852893cf0fcc32a860493c7078c53544fb8d8a13ec30549df8bea18424ecc64b0bde19fc3028491107e22124dbc6130c22017c6ac49b58d0602ac4d1c7dd1062125a4d0c5830b52157a4cec403081e) (q (ReplayFast.packedGroup 6 0x37c42cd81ad036a41c26fac85109f937c6013844508920f440688019016a06f47c14da3a15637d2660c3b7084532662c785e4923f01b448f90371db923860148019093a238248fc0270896112489348ff839a1fa608492b48713076c95a4027871201cc013911f08a64472013c3d10712009c1dd87e902ce0ec43f4807300e223fc874913d221e44c416e80f104e643d247fc07300e2114c85890e7221a44bc16e80ef21e91fa6039806f206a114c81c44cf876e1d3a191c323089e114489e4323a266114c89b40278712009c039909508a6424a162c10911fd092e2ed82c4804f0e241e8816b01da036c068807300e201bc0128019037a06d401390e7206a3e1483981cd016606ac152835704964c4c15d90bf21fa4c7410882e31931092e01280db03560d5c0378073206a01c4873910d0496133c139921f0f1a44bc3f48dd51b4643f2013c38900e601bc22990390712114c039807121d20f441c48453064606f403980271f0d23fe47f84ce91c3141c20d40638b36129a013c0db004a06b4013838907a2034400c80b50166018c98982bb08a6113c039891f1be2126447090c121fe026c1378cc09be3114c2278073226d247e03984b3095e238424c857322692386039913a80c7073401280db03560d5c229816b01da01cc125891f11c2018c257913a923f034400c80b501661a3c06d8025035a166c039806d0eae12646f8874e91c3026404d90fb22160db4139921f2259092e039802505ba0ba417191091baa43c2031c0d1003202cc15281cd021205ac076803d00e6018c085934524d21e3494d807f099e38d412588e125d243c2191c1b500e641d2013c38907a201cc3a680270bd63a340da891f08a60c8c83a4cc185c622a248fc0731f0a393483943238b723302013ced106460f4403985df06461d343a3874b071201cc036875707a2009c77382c5123e322c71a4ee780e606d48394323871201cc0388e4d1d1a3e147b682c51dce0c8c7bc4ee780e61d343a3874b00da1d5c6454ed187120f440b5812700e601bc036911d032e0b1447b4e8d837a0f42726c0db01a2009400c90d1016538d688c80731f7609bc859443181da07fa1c4c06d00e60f4476c83891d1a06f42188e34858b1774162443180da01cc0378e65039a04240b292b50f6a1ffc068801901660a9472684311d8d3936036807300de39940e6810902ca4ad43d7929b00e23acc06d802505c6085c974835703563c3a218c0d1003202cc152807100e601b475988e105763a74768826d05ba10c2470c0d100320b04059438980e601b40378e650212064c038807300da3acc0378e6501b6034401283891dfe0eec1d881db1da23b9c77e82dd01ee0c74259889f24ce39ec4708e4d03553d2e01480190b3a4392013c019004e0b2c11e49918dc61432304c54f0b4213a428643d18c120f44039806d13223eac76c499187a218247a589909deb01cc0368ef51de23bf42268f009deb272c77b84411e15352e03980710e26190a4e5c4471de9264603689911ca118264e584510c120f440398d4b00e63d2c8004e3f8e2614a26b7c2af0159272e03983d10c12445c7a58ff88c130f440398d4b07a211142258609031a3fea304c3d1088a112c8578ffa8637018c076816911b6240471f831b12050f463048025003241fc6b783d1139601b47284d6f87a201b422484471ca90f460398d6f07a13fbe190881909b535be6b786089b1b01cc03786e30dae14a2304c07300da18242858d8d1c9118260368fef0c123b7422591268c133fbc03684490c1239227f7c0730c123fba8a2c6db0a514506077827305ba21e60858da50f1a000c03f431b863621e2700c0dd00524c441d8807a9be338042278df0a27f085c101512b85c64a6288cc2ef04e63eea87ac1d9243d43962cf841aa1a30df40d550c9891611b282cc26d20b142ae01480190dea1bcc20f477581121dd2848c5851f1d35be285818d1add41fe285818d02693eae77084431dad393638b907e87a301b47268ffd08a640021e7cfab1f8206dc793432384e6247a18dc62705d64a44946842f00260f441e7926706460c6c38d878111611e1e3c3871aa09720b494691872522002c95a4ef588863bd2819d28d085d40a62f886790c0d406e480871f23a21c8437b88fb0caa42aa7aec5f50c253aee8148eba9e9706348574eef8bde1812741c2e9243d191622291388c83191436b86409c9707347894d8d9fde112c7f84d4b9a961144222911e9a97445c225911a91c7111488c4609804a006409d42c580e601b474182c51db2114c88f45df8bbe412c0dd8f5c8bbf06f40da8f4a89ab49640a242c59dde113c741843f11d601cc03782c502c613544cf90c9206605a484844238de6108a26ac2c502c63bbc74180db01a201bc2ef820d09a9177e0b581691b191356039806f2036059c7e042c59dde3a0c26984d50bbe1824229807300e201bc00c802721d240e480081930212425444787af230e1e6c3c9931d099e4304887823d054a0b144448f868c13113c2298e8309a610fc4758073120223c439088b3117222c443f8835228e182447188f891fb13a42d08d4a91c744dc208854e8f331c4c83046098c1223ec3cc86910d46240c316c6f90eb5182637d85ef0c5a182413788e28f3301cc03887130c8e17b4302867911f9177e777844f08a6) (ReplayFast.packedGroup 6 0x1be467f89a0a267102c4ef513183ce046c0d6512f87021d72888cc8518e21ca48884ed39da6225a896c4c709e24c0288cc5f5221d445e29e8136a22345644d0510f8e0e18f2886c3e500661bc439a87090a5213c41848160a21717cc6a049a189c22682884c70f192543fe27986e8a1fb1c1464950fb8c8218f419e90f58dc614a2878c4f302ba3512875c6e302ba0492874c15d21cf13cc09250e58d221aba868c461219f1534922487190b621c2860c021048542fe3b690b38d961d3a858c2ff0d6d42be26386b2a1571bc43a750a1843e185a84bc23b0c2d42564358896a1271bac3778b76a0ff077c0704d8980ce36226a0c72b1a8141d639487df12ab22cc918400980122552839c6f922a941c6459871aa0c3117c0cb505b96e22dd482cc6ed202d40e611282a2a06f034c1518031035540d6382876ca057045409d501b870a220c997875ca02f1cac33c85f11a81404e37c8d00a0034c643904ff98df21bf459d4fe78e5e1cac5a34d498e5635227ddc7290e562e8254fc0f1153d26d62ca89b49b67146c6d94d758e0235d214bc1d5052d3eae2638de08637192418d4cd58e8633527cec0f120b53e2e8508fe693b30fcc4ec4ea181ee0be26ebc0691bad36d60788db499af076c66b439385ca0e4a5d6c2751759120e07784829be31b947504d6f8cf237c2022c0451add272e22589ca9efb075c7be49fb8cf227ea64bc6f5192d378e25f8de29f0f1a1c35b48a585ca2292450c0f51141154e0798552913b01ac44e4901895e24026e1c6791b853e160f6932a9a531614694488981ca2222437c37b10dd3e0e3998735036200cc90480df260207a403d457183d615c2679c68319e53d960268f64997307ac65c4f798d121a1c7bc80d501713de6344868708fa008405d4f6f87b214327b6c01f05393d2e313877e9e1f15e437391949e0b035414e803508f93bd639487dc9dcf1b6c1b84ed3916a1c6a682c7dd1062124a4bfc3090689226e33b897f0d0a25cc682889b107e026c04a868712b63b4c24a83f312ae0fdc29689609da71a1c2ca895a9da30e747ce47e78c9a08cc3408d6c850319341198681050235b443f87e69d6f00c400e82429d430dcc1bc837d0f613a36007842699bb22ec669425b99ba096a726c6e50c8538f6077877e9c734874040477f99ba1dfa71ac4cd03e21d9c2ec4e1b842e3dba700c5cd1a3537d602d813a9be30fdc6e14da388920c8a6c6d195057246a26bec3f707ea29fa2b8c1230ae1330e07c8cc29a9713ac2bc4d3b83d604f25dfc589239d267e37483dd123f17f401b49038df2478c3ad49018796121c23648fb875223e61bd919491ef089414e48f58096113430183fc91e3046c96748eb804204ca472c7130c79236e16f80f722c120ae02c80b28f334a3421344cf8cfe181218dc6fb0bde386c38d40278c4e404a004c009004e01bc036902b1cd1009e013800900de11247694009804e0c6c22284490896002489c43d18b42143218dc0091de9064e2c284e109f900260c9843f0012009c1e8806d0636133c0b387990a56267c74747998052006420f879900e201b441589770c463ada415c06d1e15133e267852f123e133c391831b03260fac004807300de23cc29a88f711d6162c2d2852909be13f442888730bc9133e00488db00120c6c0c9852b11ee406c45d885719310c6e0c983eb00120f440848127087e01b40b281cd099e176c47a854f1202406c28388b311724ad443f882b230e1e4c18d88fd11f219542d98457007a03b403f856511ca1a3c1bf8d3a8637133c1e88165001223d480d88bb10ae22e441589010dd6176c21f854f0a0607340c983eb004e01cc038806f11e216342f085a5097a36342948d4b0e2e1c3c47d89030c9e1ca422b831b21d523d6004852f11b738741e844cf87a2059400488f70a6a0f440b2800911ee10fc0e683eb0212009c0148019120214ac20f88f3256a1edc40d88db099e1c7c25e85b1116616142708df491b71bdc37d906111f5133e21f800907a20594480852b11e600a400c841f1e96236c0e6819307d60424013807300e21c7c45988b9116221444159147099e240c8e1875b0d2212fc17686411b4a23ec076861f08ad133e039806f0e1e170c830852913d6137c47a858509f9092e3ad91490e3d064e00483d1005200640c98165049623dc6be800907a2133c2088e1c899f0f440c98165001210fc12588f700520064295841e858b084482c4193804e11240048193004e10fc48f8f4b058a42ac8678e01099d0b1622490168327267c80b4009804e0f4448f8009058a368c0c981630212405c0e680f504962efa6d5cdab0bc9368e0c98163021201c40368f051d6e3a3c25b83cd039a4ad43db934d085e188c78542c5858a10fc01480191b4614c420d4da3858a002448f819307a201b424c8da31be206f47474df187a2002448f8193037a405a6d1c009004e01b471c84471c792f6e36886cb0a510a6e1b3829a91c308f430b48cf8b3606b2162cef50013009c225844907a2247c0c9816300e223846f88e3521d600240768449007a04247508bda80130b1421f84450892368c225800901a244e44678c8b222138d6224844b1c6937c6224844b212d2386013891f089611240c99097004e112c22483d1087e37c44708e35837a3e2a6f8c027089211141e880db004a)))) (q (q (ReplayFast.packedGroup 6 0x2d947b691f708c62d9434386850d12164c8cb8b690e0e1c9411f8a5906a608cc09b8a1b02563f5432c85391695465e377905d94b208cc8cb4f6d862a2d8c5cb80ab1eda2e543838725047e29841a981371c3e3c64797827d04f609c47128f1f1e36405e181905c9edb1c042c891d696cb2d947b686ef0d0e1a145b5859323852d9639586ef0d0e1a1433b8b63172e2e442c88c4e8aeb0acc39581290d0e1a142318b650aea2cac8fb8b328aeb15d40944f6d8b221cac6a445758e861a24861874923721c5439a80a3162e35dc2ba8f6d1bd2364401b4b6596ca0ace09486890d0e46c4342867708c62b1c55f8acf23ea17c42c883f7062a405c8fc8acd0e0e1c941a98a130256140442a88390cde1a4415986410bfa098a8fcc1290d12118c1ab86770d0a1a1c5638abf0b2208d25b2c72b02521a1c342846316ca118c09491f90e561a1c34286770be619bc44b8839104247f43f391f714b147f63778b630b221f728fcc6870d0a1cac8fc869316cb2d948fb8b90a3f31cac5b58b9723ef16446a451f58d0e1a1434487430e6a118c5638abf15720fdc18490170e2a42fc2638f5923e311f41f286e8a17f1a1c8d886890c8223dc6bb50178d121a1456385f10d0e2afc33b91eb159219bc44b8821099e19345224129a17e04a2696c5ef0df64bc259acf472331216633c867d158d0a1637d8b34825304a42cd83ed05091ac630c8613082a34b2142c2850252166c23b86b1014617ac4af88588d6304a42cd905b08c604a4142859b08ee028c4af8b7516e22dbc8498dbb0b1e1b447a385790d221ac2142c1290b360fb41424fc38e2e3f0a705c6ef1c150a1609490b1050925c609b8cf890b33d7c10280e08ce721643df816e850b11dc051828512fa166c6dd86d10af2069c8da8f86850b3eec80b86730b261bbc23182848d63069c8da86b28ce7118c2c986ef0b3611dc0518b9712e22b1c599867d0e020dec6dd86d10da615e40d387df0fba46d446a88390d621a443398d810eb9405e2c9859b08c647c43779017050635da8f9c65513f547c67dd85930dde1cd45cb8ac70cfa0dec8559013172947ae92e8acea35b1c143b44129a17e04a28d3c7030dda192438e50bf86f642fa41ec59316ce2b2c57f8b9317320fdc05585ef092a20f441084cf0c92192c5cf853916ad46663958b91172a17cc3ee870510721da4348866ea30b2da45b1870523321da28abc93d0e56164c37787df11663c3c11a914316653c3e5b28cd316c50c6e5638abf06362b22094c12911c3164c8c2412982522dd485888e102523c3a885c05701753c3e2318b710dda0a126f9c69105de1ad26a4c3f70cf61bbc3f187d9202e20fc4108495055635ba094d0b10252118c7dd88e123cd313e3ee8839051125be3778284927b19e48ab4129a16204a4470c75f226e11f23afc035004223821f6c6f31b750a262f986930cdd04b633e867b157d04a662791b12162118c094812d0e9a15b41ba919507021b9418491db0dde0a1414442b38d221a4c8878ac885131cac5cb8b95158e2ccc6f987010fbe2e4446a893d221d0a168728f46825b04a4858873523b61cac37784630fc620fc1bd90ab172a2da456683f701561252094cc4f236242c41ab846302521d342b68375232a0e0436d86e523b604b414282358dde08d480b412d8e561bbc5cb8ac70df21f7c6f988d5172204b43ae4129989e46c4858835708c60acc1bd8dbb1e1e1b4c0cc8371070204a436786cb23b608d4142c6ef16d6470c7a3812d8d2218f2094c09923b61cac3778b9716c62b1c4b786f9050a0a24055875f0e761f8c3ef87cf107e23540e181c5092a124c3ae81d101ea04b409483ed096a48d211ac3f70be21cac37787e30fb23d1c41f882105ce12546b784cf015602a41098d9f0cae08d2159d1db0e561bbc80b8d490e762d8c56386910fee02ac15982ef0d65313e627910b230b16545ae510b8b26313a82dc6f11b75313e23190b1050647a48c2905b216247a48c288f7050646c4231910a962f0dec184839506e52bfe58b86810cfe2bfa58bcb170d06313a8abc67d0cf62bea885cfbb23ce1bbc8d391ad202e1a442f691572215479e37791e6a3d300c414e51e795962e4c5b3868307ee02ac3f1883f092946167b69185006a23861f383d911c1461623e913b230947962c9858f0b2a30d28f1c057016947762ca8c3a99a7192466951db8cf619e45b151d989de35128ebc6ef1a01454e26791532461473e4208500a38f0cf432049559a9e25528e1cb6316ca1a4c7a351b989ee06a42bc49d989a6276285fc735073242fc3b6856d10df1b6c437431b87ee0c6a8d9c3a30e221db2885cb6317262e4433d910a9aaf355c2804d918e6a0c246c851a7a34e35228d8c3df098611f28d6cd41234f19ec82c8b62a337131c3554ee79dce1db28ccc6911e8d45168a29194a32f195c8c5c72b0be219e48b8d1830c0d3d1e39585f10cf23d1a8b7d05912e545a62fa91678e261ba268cc7351a31458e3989162955b196c3278aac9edf028c01b81331edd458e38786e8a2c30dfc855515d912e20844fb40dd8dd61bb45ca40298052037267ec67919f9456e32b8ab681bb0374980515987ce4c028abc7130c8d45364208884a26b131c89a514b87ce0f64308513b845a087c3095139a60244de26386aea26b0a8c01a930099ff) (q (ReplayFast.packedGroup 6 0x150e2ce85431ef2120401a803300420f947b74647838a48143d69109038a481424083e707ca00d43d684c70c8e468409486f508c62e0c5b48b8d174619ec2d48f6d0f9e2e6a2fec7150bfa1ba25b9c58f0b1231a2323c1c5240a1eb488481c5240a12041f28021006600d4014812921421eb42408035098e341c14e8d7723ae476c1bd83e70066037c8d080a308c643440d691b70c8e0e049058c6716e62e245bf85a91131319e5678b9d0c92319a905cb9716e62e42903c07d02dd48167bc8128a3fb23dc1b84647a3f21b6c32351f9853a4652868c58f0b122dea850c59d0bd608247b7505d8e921aba7bcc6f50d0e16846dd4d9189a6178238ec6eb0e391f3e6c890c2892b0c2464b41c58e5604a437a846309d616642bc81991b7619dc34486850d0e071406e8b69159a165487e41c5a3f204a427585990af2069c37a8dbb1e1e1a1c34286890cee06643958463038a12543e781290dea16646dd86890d0a1a1c231872b09d615e40cc867723f207142f8852d157e428455e47cf88c604a439584eb0b3215e40cc86f51b7619dc34486850d0e47e40e286eb0fba1cec41887cf21a2417224ac5f10dd61a1c34486770e562dac56780ab0fba319c41884950c063de2633c6eb231608cc53441c58dd6319c0e28b62a0271bac80941c58fba1cec41887cf038947e62ca91f8a143195485051f9825213ac2cc8579034e1bd46dd8687166a1a1429f896f0be23c3c344867716d62afc5a586f90caa1c6c459887f0c0e08cc52c4f0f87323c3a8fbc68513bd47d62fc82390c25473e1198a5ea1fb1f8c05587cd107e0712868c0ab038b12540e283eb024e1432633cb6301562b1a62ec58f1719311e2c78595188d2cd62c7859516c125be2ca8b628ebf1664275831b80be016c28642358d0a1d7a094c23516ea25bc18d8687025200a48d080a318ce2cd435784c7260200d41f391ce966b1a1c8cd86ae92df25bc18dc31b046a04a48d084630f5a120406a84c721fa00841f383d9221e479c8688b34987331742c38c3896e71a4c144920d1ba52cd65b88b73166a192c5a651e78d0a1aba59acb7916e22d748ed8b73169a0a241f9915c863704a418d868523ae25bc59a4c6d98da0a728ebc68522a50c6e18d812912de319c01491a10146470c2639301006a0f9c34386ab239f0a746bb86b70606098c8e786db0c85473e1bd80e1053a0e5c1b851c38d0e1aba8dcc67d0fbd0c6e6338235063546ce2d48f6c86371cac5bb8b7916e2476c18d4d078d12341a8abc5890b1e316a8a9d14b090145168d79230a2230c241bc510d8cf237144fb50c38e26191a850c3f322a53db6144920d1b0108d663382349a931a043ef4c7797022e4c5658b9f17322cdc3968681234d319e094839918ce1dbc4b78c7699ff0fd44fb89319262221263bc4c70f59319e1bd83990ede3b9c2638f6d260125be34390b08567460c4fb423582524684159874b0d121a1c3d68481006a0a743a482350bd60f9401980df1aee08240d681612289235e404882e846b04a415982350d0e12043d691a101be428211ac12905661a1c85f86850d1219dc231823522221ca463384e119fe312c8d98c76846b118c09482b30cee1d2c34486850d0e235c11a464784c6191a46bc72b217e430c46b8b691a922b3246bc5f10e5642fc886896f11ae35245b0496f92de455a886cac511ae2b0a861d0c3172908d623190bf06ae2e8c5b58235172d428629e910c93b32e4c5c58b67173227645ab4c6d8bf24282633c72918ce1bbc5868c6d18e21a04809511195fe319c6398c8118b21cb427091b299ff1bbc67f911098cf16142c58c66a3670fdc705519987ea13f28cbc2630c85360634986ff0eb526862708e0a91af13842f886f90e561bbc4d085a910be2184426886b1072235c1828cfd1b0247328c2c23322a9455e5af83f722a5430e5be8cff170d42fe2c285910b1631024b7c65714b90ace09490b1166a42c4159812912dd3db601a829c92df164c377846317023eec5d08b9315963db4340896f11862e2c42d89a092df0dec051859f12de36ec2f580df215e1b4c1d991b706e247a40d65017825628aa4b7d3010042167c6718f5f01650ace2c9846312de04a42c990b1202e1cac37784630fb2230c429885b166a0aca80bc859166b1d7c89c483d8db61b9431e42b38b262df45cb84e113422e1c29b8e1f09fd04a609486770e861d243428687056620f48d98b3516ea35643958b5d16e22dcc5968b770b2a469a7bcc55510720adc6f9866e907b04a4344868705661a1433b8ac11f762d745bc8b710b2a02ac18d8b770d0a2dc43768b750d0e2d748d8867708c61f747a388310d221a4c24a8b7307d60fcc5a686b50a9a190485f901708c10c6e3768b5d0b2a1be43ef88b31ace296a159c1290d0e1a1434484630566356418d883c9e1f1a1c86186890e96028c3b78ee7098e3c140704b358e6a1c1481a90fd0ed211f47ac83e50af20dac374431b82520acc23185930e56356437786870d0a1a2433b831b0fbe22cc59a8d491e1e461259ac59323661bbc1ab915723310c6e2c98d590dde1a14344867706362b3438287690d222cd218dc6890d0a1a1c6ac867706350ace094846305661a1c34286891edb164c7dd91e696cb1fec4174575a39e2212159c72b02521a2434386851ef219dc23182b30aea) (ReplayFast.packedGroup 6 0x8da456c2ed11593c260348f08a097019c93444a580ce412a251c4a50e92128a9a7c44f00820202663c7e10f2601fc0028258911f05a47ce8449230e223c0098003198d4d2e04b906ea68b01448e44d498dda35226abc6ef1aad4d062e185eaa67b161c3ec531d8b2e4c7299cd1ab02694cd6027808aa6631a144cb5263a36a498c997c74b0d654cb62e485eaa657082c99053298d4e03828dfc4770aed2efe2c484e1025613fc8df8bbea6430e7c070531f84160f0298ec5bd0bd54c6635586aea62f014c04744a9813a028c254531582ba0d22988c6e71a854c3e21d86a511c902de07c80b6a61b17dc2048610a60f186430985f70835150e2c285429cbb05ac0b28e5ca60b0ecc03d53038dca1b5c1a34c4b8c6e1ba25fccc4b0b1616445fc52fd8e2a190a97dc08f028d4be6240807aa27744ec15152f58bf230ea979ca5d08ce2962745c5b91a35397e85b8f81055643da48bc9171d16397c72450018cb640025f8c72f0e562fc25eec6830cfa2f7287fc71321fd43be04f80a12329198e877866321514bc634184d30b1a36aa977d28f0d694b1e05192c6a5d707c41b952d38e664baa3a9d2d30ea54bb632d864f15694bae94a8bc789de2f1a973c23508f94b8e145835ea5c31a148fb92231eb94b7e02f8610a46b1b941109234a5b72c5c1aa52c983ce046c0b04cef806233ba963c3d9006d34ce37c8d32a58b1bac83a52bf890217dc1ec8616a57b4ad495dc00b02154ade17f82d8a5674a3c35952af85fe4ab615182d0a24b449456652aba62201ea954c3e508f54a9e13291d2990b132421e4b25990a2c92952d2110af94a0638a92950dd130b661686511519419e9408e9b20ce4272951ca9d03262a92892cb4905162e7a642cc8505162fca889d11322494a8622384531db14a7e287851723014a6638b90fe9a031bac5e68d00a52b0c2c94a51cba1e2472c64b432d865a1ba294bc51f0a261ba2947c0d50d554a069479280a52b0c3401b51498df24522125c6f9049545060349140a52716348944ab78ca22ada894c4d30bc9444e89487592225124633d8490a51f09e41368eaca5173b84883827321c14a2638b84f3061a1ba2943c64f14ad474e38b91d2a507055c1a14d479a8e153a940d0cd20ce3b3a93fc05d027149f60af8d44a4f7045c08c86e8a4f349e486682771d9d49e613a827f1d5911d68bb8ce308ea45fa31fc7130c7d49de2f8866e9ae3131c6b8526d87ee49b293ac5c31ab149c61cc8c889b87370c0c95227a44e230a936c3f5180115961fa86590ac949ae2e3876ea4cb17cc3385263a36a0f1279dc66f1e76158a7b6c72b0b0e3db248fc7130dd217ec48f52618cae2aaa92fc4050a19497636385608faf20643eb51858be219e48c2525b81ea0672907c5a5241d461632b9184a4af13bc67452538d0e12aa6b7c3f70aea35ba8aed15d110d493e32486571551493644a846319f945361fb83f517f1370e8a68dc2926724cc43e51fd861247f44bf4d71814635c2925c56514c9492618891f891df23bc2f152418d0e42aa443c5f10ce10ace39582b28fef1fdc443523f84662822818c7dd0be240c2442c2510c5520de79d866e85a701cc1694457910a20dc22b4aff81fe024249ec93d15fd48ee35b838708c1462e376918a8c1b064c8a6860ca46b1844917c05f0479428639a90a0a2931c7c8a4875ca35b1a442d291aca45b1a441c091bca45713143d6522988c60fac250522790b61582912c99d0c21488e02f91dfa3be106a90fc32f06e1486e3ef88d50eb5430e1cc90c2a42f1ca43958c84a423131423e520f8d221da28d7c6a70d5d24d63898934a21f17d430a4d39869e34e285fc6851eb930ee3428612986b42fc61a48318e1e3dba248c4e108ce0fc426984fd092220c442a4b09a35e1c7a57acaf50d0619ec5844af5987619f457a412d825a443c565520d82ae22da63bc39518ed316e00f8035083530d661a858d0b0630ca61acc350b0e316a7e1c6bd1c1538663798fc298972fd42c68c06933f1cac4cf4b1389c2386257ccb130cf619f457c4b1398961a0c5894cdd90823372905c7010eb948162c58500a3b70c3c1b84bcd8df21bf437d8bcca36f1eb48a7c4c5098e46b2438c72d0e562e022f0c5830bc221c42b151338dd64002887c68316cd44261b9837501420c3a87ec09f01420dd2187c30f062200da861c3750142430a437c86f1edd31c6396872b18e1430e1cc91b6a1430dc43d886e89edf0e643b64f6d9186216c8a74dd38822360e1ec847c98b3316433d867d16053166591868318b1315e2f986931b06374a590cb210cf619f45804b2196421a0c62b4c778e2e25fa639c6852155276634591329343460411e499f8e521cb4639464786120e8c1b845438e5a268224ac735006e0c3c4cf41c583f20a1a094c3d9090100a609486470052150c90286470f5a131c68381c51716191c5c08583240a12041f387ad098e46840948463046a12545cf910f0a8a276224ac1c50c8e48142408235006a1eb45c583e7098e468409487191702160c24a90c318ed191e094852b0c8d3c3e0fc81c08c8f191c094859909d615e40d38199038a1bd423192051b7619dc34486851e1e2d9c59a8acb01ba3eec87e4c698e52404a633c6891a311f3e3428618892b1cd424a46478a5e04a20e2c1290a5e04a40e280290c8e))) (q (q (ReplayFast.packedGroup 6 0x27404980a1013e38cc7748e771d860a3473080a91dd93b0606b802b03060582146c0a31dd20274719802f00360a342a48541083e272c77284a31bcb122c4e0428d81463ba404e8e3301b200bc95580d70036027c0c785d90b360c9c29c84211dd605064e58489138102a60e9810d079a12dc2ad8cd7113a3794414882d2486306c8c38f7d08da4ad4146828f014e02a40a04ebf923a3a5e050809f1d2d39ee73d87b29d3b028404f837d06e93a5e1bd83749cf739ec8348a03014602847608edb0d4619ac77147918142027c7398ecd113a1e447be4e7b8d4600b49288640924338bc74b82af1d7d23e649088f91cf61a8c74e4e7b9cf6280a763c0d70142027c19788fa9d3b028476380a31df63c0c3358a029cf7028c77d89fd1cf6264c77f89db276a27441f98ef091f31c1c392870b0e0e0284016809f04c6190c37288f902e924869f493ef1242193432585391231248600d802d1d3a24829f7c9fd27db193449453b5805e006c4ed842108ce0c9c4f64eff805e006c4c993b508c139ee4fe875701b2035c051802f0036027c73d818f0bb2166c19389db084227941fb8ef09cf7027c73d80a31dfe27b49f5c4ef0afd3ace78186211d654fa6492801b005a3a761328eb304e2090c74e511981423b1c0518efb1e0619ac501911913fd1ac634586b0a7cf1d343a5840b095618649898f86a7cb00d40198312a7c71a2c30853e18d1242aa4c8c5a10822264407453df8e5619ec2ca87de9f2300cc27a8ce91f2215da6e2c6551b894f76398874ea12f1a3420b9096a7b30b5c07e80b493df17344f74e178b1e1f7a3fbccc527b2385a15bc681056e1fdc30553d7a7ae2dda366c7450d9a063c04f80e0a7b70e641ce891ca7b3112470353d787ee2da266ac6d30e8e00b4050801b013a43bc66a810e829304240a453d58932339290cca5f170e08cc5624a4394864daa302d2190c094596258916526d54f4e0ec87e8a69f03c49a742b38cf20aca9e8d3290fb54f3e2ea8c92a79b4d7457453cb81be1d0c8bd53c9a76e1aba900c0f724014f1e38a834c9e7719ec23385871e7522163818884a78b077c94e53c383ca077c43753c186de32e4850456f87ca15bc9804d3b9a7615da476c69111d9353e6a79070a77f0cdc13153bd873a1eca9ddc68d0c254ee607f820ca76f13346e752eb8e1e175c3b64789870a1bf432884e30f1248c24aac3f10b2219fc32a8954a55307ac97550d389de4aa2851c59b0aed138e12884e29d77428c75d8ea4a147428c139826f2169428e851827921a54ed6210853f08393996032806700d639929c4c0ef04fe4e229d9c06501de0b6c0d053b18a263e329cbd39704f20bca9d7c6f50e6616643a753ad8b5218b28f9c597035902de02680b6a08b4aac1ec807a9267161427085f107ee133c23389329b8b37148f94fff870a0c1c1af4f459ffe41147a253ab8d16186208cc115023215e27ffc1bd1e893cfe0de81b51e7d3d2e25f8f4a879701041e5848b1ffe4ea60728082a74f073c07a8320a74b4c843b6504987e6133a7adc6ef0b261f7a7a4cf49037606d47ad4f499e9206f48244f579eae3c6a7d0cfa9036e3efa7abcfa1036e3ed27a2cf57036a3d12822c1bb20893ec67e48f2f036e3ec29d1c23317294e8659982331571268602889a0859b0b340705397807e4e5a9cfc27f010d4e761348265066a47529cdc03102654e666f482a09dff3bfc2ad8efa9faf0ba41728fd6a4670b7c9195011839e40429cbc27900fd4e561e684b708514e4e01d8080a71f00749c75391860e0d827c8c1eb035539767c88e5d1c8d480617092011d414e3e019841ca71b0594790538b81320b6c1539202a7130b6c17c538780a2090c11e868d0c214e161128262a707013c09c538199ea10a49bfc00f002a080a9bec3d92421235e30f842f11ae1a7a23fc68908fd4b869708a46a6f74ba494a91d2a6f312bc26c52e1a5c22c0432886570cb62bf457d8ae725ab10dc38985f523ee4b5485f52e1948e14bc29c92e0a5ab103c96a8642a5c32b9c329865915fa4b8457d53778b2604ac28053758b4a15da974c5fb0872190a339c6730a0141d6262847a8fdf16243ef43598dd6165483a421986b208643f792e8a6bb17c4413883926ba181a97fc37f25fd46ee02f92c68ac346ec2b050318dda40c271ec2dd1c794dce106859f192906160328184a6e3121c47a536f83b61fa29b5c4b7079a109a0bdc1e102f608329b4c1db02993e460b581691f21352e2cc8d4a93131a248c9497781de020a4a4c793010123762c687de89c70c1c192416d82da14b4004416d8e12260c38787130e2e1bdc4a4898912ee1c7c00488b3117614ec42887bd10ae009400c813911ce25ac4af858b11ba036c0688071041a387427f8501238207e427185ab0bca05b40b78fb5008203c412a825302814d9e27785cd0a514d8e0b381651d254d8637286d706913846708871aa6bf19e443f88951ada4d76443823105060b429adc07300e201bc9acc71525fa4d5e372834ca6ab264430b53538f5a1a1c671535183e236ec1d450559bd2415293bc63904c93e762588f9c9d430b84750439383aa0e4a47fc16511fd455e33c9276910f19e44434d3f8b26455a4fbc67913ed03a63458d3e808b03a40224e8b8b2e3a2a8fac68d23e92fc63948bf08283019c0a052698e5a) (ReplayFast.packedGroup 6 0xebc09c83a312c608f448585df1243390c13d8e4691f310dc04948d785560aa47e7489d813e3a2a448c37b21dd22061ce8c8890cf1bb47a344978156125a191c37f06f6043a166c44b0645024e04982cd130d1e464408f9e8d9b3d4481f81bb1f650b36385891d0046035c06c80cf0e160b3400d80a1005a027c74b839911f61b6c39283af074608f448585df84ee09fc13e909a8747027400d80a1005a0b3c1d182428abb1e74946936a879f0c24877409381261c2c4c3437783763d4a0dcd0bf003602a601689a50479024e04980a9123a00b42ae8e96815302a404981b900360284016809f0d0a3afc48e83ad232a0a3611e86e50c2506e605481b90142027c48e8e9d07320ddc1d7828d0db61c9450040a9837202a2120c5df079d06e6067801b011a06e492240a9848224741cc80a887470274050868d074502a636682410126036406b809d0142027c47d86ab051a1b6c88c8a0101521c941d8892504ea38c473a81b71d111b361208093005a157613180d70142027c82f855d0e1a23ea2b3c9210ace38b41538e308acf0aa41558e9884830904049428d81b21aac01682671d66188c0544241813a028474b810f0d1a0dfc16a40938126090414643a386fa0b52146c3a313fa4fb450080d901ae008c06780a1013e0b3432086a3051a157636d8e4c88e73c643018f2488db26fc4f889dd211a251a120c09304820e8e067801b219e0232120c09313fa033c00d80a1005a027c494924514062c5c4d2834f137a09044a28233051642a2073c0a1013e0e8c888409381ce024c236870b140111b6073846d0c9a1c2c494446d8e1627f20c7d0a71d29039e04988f901ce02a43118a01031e108606c86aa8153036435580a8851b23ec75f40a9805a099c0518eb5014202a2073c02d04ce028c05080e7051a3ad4054c0a91d7a187c4ff428d8c4628040c7c623014600bc00d80a10a7214bc4e6841f08863b147798ef905c612dc1e6866b11ad039e073862313f2280429c828c81cf00b413380e7031e2802146c9cd0cb224920c7c02f003614e429789cd083e110c75840e78056035c016826701ce39640b0818f037315344c340e7805a099c3a880e71d721d9c0508ea9013e39c4757835b05ca074c0518eb50ea2063c21f936b17da20b20c7c02f00362564325844313fa1e4475840e7813e39c40e980a31d6a0f3425b802f0036156c2db886910ce4a3460d842708da10fc2218485083a3ac2054cea90cd63af2049c0d70142027c73d809301521b6c38a88fa8153063c07380a9027e43d4049802d0c864efc32180931cf63b1c3928e7b031e039c4fe8a0713da24a432c89d11dfe27d42d48ede831f028c04f93eb1cf6024c14681b9064e1ccc06c80d70046033c051809f031e1b343a685670b361c4c06b80a1013e108437288fb21de1c2c4d289fd13ca276c50189bd128a0fdc1458ec4884300b432193bf0dd10a36051809f0b2e15f436c86e30dce190c7638eff0e4a27f4494865913a106e619380a3005e006c04f9257084102a630d88f90152146407383270aa2028c73383cd096e0274713802f0036027c277842f19d220a42108c1b2192398a073ce7b11f2036406b802f00361764073852b0a66107c4e589d08153024c73d80a30142027c0548e731d92396c766855b051902a60548e7b01260a3406b80a3005606e4783847302c214f450385a90a6e27d2239c0a306623b6a0dcce7b012623e40dc828d81ae028c01580a1013e0a3447d81610a7a1b9c2bf89ec851b028c04f871506620cf497e86e30afe1c944f641b9879a12dc30d80d7014200b404f8713085e20bc90981b911f61b948cb41b9862a0cf470d8e710ab63ae2054c8f9015239aa0a0c50b083d02a60518e67079a027c72b84bd0ab60274713861b028211cc2368485091602a49da8e62828312f4819883a8153028c733809d1c4e00bc00d84850916398c20e85450841024e73d861b11f2028c04e80930142027c4c3870b11263b04146814119c202a47138e5b1cd6399c17284bd079a39a403580eb0371050638588931d820a3406c802f2556035c051809d0036028404f80e7064e15744488e2f1d9222740c7859b0a7210840a08eca913b02840518ec9013a38bc017801b0a92107c44e8ec49123039c193861b01460274017801b013e0b941ad8e291cfa22442a4841f1cf2227625189cb1bc9224604f80a31cfa0f3425b806b01ae033c049853d041a10bc73f8e6f269a4e9a2aec0e7064e036401792ab01ae008c051801b013e15740c7874d0b3614e488484211396269a2aec327014600bc00d80a1013e15242cb841f0afa1b9c4e58379134d039e06c80d70a6a1762054c70b11263b0414681d90c3601ac051809d012600ac050809f01523c1c71d8e811d9a12dc1ad82e50aba20a4946929b2522367c0738ea303763a448be8e528abb028c78383cd096e10ba054c61b014600bc00d80a1013e12f40548e7d1d920d6c172855d085e10b41e4843f1de61e46297841e8abb027c0518e7d021a0284764809d1c6e20a4416929b230e367c1c48e9f0aba058c44840a98c36027404f889d1052490c3c880a91c520d6c0868f7c8f23227441687f5230e12f40ec80a1013e39cc086855b115e1e441c285b68153186c44e928d097a07640358093013e0b94054929101d639fa146c61b0146)) (q (ReplayFast.packedGroup 6 0x12c416d82a704f6480c0e88e4d1e592ebe31c8f271e5e038c01f844b04fa020c3c687951b6a1ffc78f82db175d36d67958db5096212d479386391e6136d6795803f0c363abc6da8f269d5f040c78b80e300ca026431c8f3105ce22a40858f1303a238ba755cf2b096212cc7178f269d53040471281031e2e3cac0718ea91e363abc75582649d6348749b64eaf81c6040471281031e2e3aa478d8eb11e4e3abc1324eb182063c5c0808e251e56038c4474eaf81c6040471281031e2e3aa43fd8f1a9d57333c66684b109663c9c2928f2c9d5305a40e6826f1d063a9e6b08f209d47058c0b481611e25398e16d82a7272d05e60ed81d703a23c4c78a8f1702f2398c7124ea1999e333401881211d421ba494c871304cd3a8601886311cae099a3d0d23d1cae1eac3d08f270c3610b474fc44b1e5d34c62598d309bd337a41514e9d9e424cdc78c4e9b8c423cba74cc847108649bc95e4e9580da04040704e9381320b949484e919e420ccc78d4da187ba3682742cf2106663c4a740c4290c36188c78d8265003e491273fc0f7088239fa726c1cd1c9939fe42389d69cfb23e47904e7b88823c94029843f1cf338cc0474e77885239ce3118f2e9cc739ac78f80f704f200fc041878d247a398c78d8e311ced398e7358f1f01ee09e401f80830f2a1ffc3c6923d1cc6186c7398e779e62131c9b58f289ce73c7c13c80f705c237f417a82a71e39398e3b98f29098e398c7984e6981fe36dc7128e6b04f200fc73a48f5875e3c823fdcccd199e08a4113851a8cbb0f2473584b1084e180c1e488290fd64dc447a8f29090a20bc3fd8e6b1ce639c42638f1f1cd2197273ac0f1010539a63118f1b00e24d343cb928d004612c403580f719a239a471280ff01c207240f1929105be3c8a5b2cb65085139ce79882f71e3e39c61dd8f209cdf03dc26e4e6b889211047128c678f463c922b6c4c708fa1eb401a856d0546319c14e4e69812e3c5404d8f2901323c7466682f70c463cc478d84c720721eb447b856d18cd399e1998f209cc71124730c4bf0859363e30f8f2508e6110c6c78b6596ca197272dc4c50add395e1978f209ca7026489f4e4d8a323c4a71dc2751e5d38de17b8f2e9c5338a44234e33832a3c82718c0f705d609cc2248f4a9b0f079479648db81e607444e9469f80463cba335c8db1e3a44ac3f2881d0d3e19ac79485732341236e26481f100da29ac07f8f17039a236a5d6c4b51e55274e31082750536026404b800d1e3a3c545d6836d054a485214dc2dd00d2080c1629203041e085c78c82a51e3a0a6c6c382a106d247e20b8c62102e2274a717c5271e5905c6000800d02e138b604d84af2645236e2938f1285ef0b8407b84b100d6111c7168ea104fe09d413d8e251e423c6c78c8173266e3c5c79181cf05ee363c1e3800f079a236c0ce8f290bba12149088f2c85ef38b4750827b1e3209fc7128f2102e63c5c13a8f1b266e3c8c0e780f705c20bdc15284b100d64a34948809911ee3c72716c61f088e12c43fe8e29a51a10b2713c1831e41386e2588f2a9b3f367c78b85af02363c540ea8de587623c8a6cfc1cb1e2a060c9644d61875e3c8a69ac3bb1e2d33860488c8782fe3c82601c627079212fc2174beda6521aca4f8c72b13e12ea6340867f1605281e7a28f428a37146c28886e88a4b148429291d4940306c40f949ff93fe0aac1538f3893ff3cd4154902293fb4a546a149f9942604ac56049f18e5a1cbc5f4448b93e2400c2458f2a93e312342438f2893d34bac35549e5a4de23fa4f0c05d0275277602a813a93af121c9bc49d58eb2300a4e9c2eb04ee4c8a4e8c163026d26fe99284d8931b369425289798026109a4acc959216e43841378ee092b3256413b82711d35256684e827d1d59254e93c928a8ad707ac2b59208925f3e2c7428e92924f48d411f491b84e209dc75341759fd605d472a82731fc5246609081aa82eb05d413a8e4492171c24392852f0bbf063409b418f9d76242c2ef818e92173aec13d827d04e23aaa482c44908823bda47cc101032a0242333c10108d3014c046428d82020242011c9a51216008c00d802d047a42fc4bc402392161a1400d802d134a008c14688908047242c0118651134a241449384690c9e2464049891b08ce19ec2f986670dd626fc48a489d89d2459a333c55112b111a6015801b08d241e409d446980461bac051809f08d207d44b483270cce22744d288f91f4e13bc2bf85a512da3eec143858d0b16274a333c09f0146495a234c96900460c9c4b189811a6a11a4333866b125e3e9c4c6492f8e561bac37c89a5125e0a2c3ef895311aa44bc4e8490b8046242c4ba49d18146028404f837506f21d34373857c939b24147aa892689531a2c25444ff89c204ac27f49bf851635024ddc28b01460274050809f01563dcc7a08467034626ea485c6571215258e2c985950b1e274c4c989e092b3163c2c48ba9132627a2234c0a3013a027c2348959190e41324acc0a3013a027c2348fac8953168420884a8924b24944eb858313a924962c3858d13d123e64888cf325c120de2d289f2874716846b0432388ce19ec41b855e8127028c04e840b0945008e4c38093005e00ac00d802d004614e4806417584ee09fc7ec4023805e23e401180cf0056006c016809f0e1614f44498323011a098c0ba91090a5e) (ReplayFast.packedGroup 6 0x2120acc08501b6035c6678ccd007e010478c8f25043a09941318715067605646d0408583e6021479880bf01a63cbc1308f270c3e1f440ca4261829602143fd826500ee1c543198f1f1e423cc417081731e2e0c5405f81c9199e3334197832b1e461ba42a987f9102e0e443ac85211e590656797814b062a05cc78b80851e623c4c0ca80771e3e03cc29282279cae3c8a0cac0851e6202fc069801f043a49140ca865d1e5507ce0428f311e26389445481f3044d021678980bf01a610ac1328263010a49dc30d83151e4e1f4471281691e2e3c840ef81e503c63c546d48f2d1e4609849b447d19e5e058c922809100a2014c21f8f2508e60f2479584b116c910ae069801f085638cc922442b9c4a1f4478b842b1b0d1f460f98f128857087478c803f044a3c7404c80bf03923c5c0f18f2305ca3cbc795845301e212cc0c242618f5e1edc94d934d04c2083c10e82251e323c7445282a718cd098613292770c363c9c79784bd089610b2113cf1703c63c8c0f28f2d03be3c5405f822704ca098c042861b062a3cc43e887b5101222b2113cf1703c63c8c0ef8f15017e089c1128f1d06f20d6c1008a0a83e7389405f80ed02d210ac7988085043a3c6401f807f0f1a49640f981c904c115be6d492b4885738940b480ed03922eb42b7842b0002000c01f904b1e320b8417381f31e3e3b3478e442b82d202fc2b780ed039210ac03f800b151d10ae4548065017e0724076856f119647fc78a82ed03d23c8a0a5c26301a6007c922853b011902fe069814b1e2610ac05f88e504c6007c643924491cb052c742442b82963c4c069816308563894922801f1cce098a215c14b1e263c8475c892c829710ac18a814b1c4a02fc454816900fa3cc478b892d03be079410e8de71b523cb493b861b1e4e4da425e88e48857034c131801f043a10ac0b19245125a3892215c263044e08a46678ccd0a36098c00f80d3017e023421f81731e2e4e1478e809904d2186c0e48f271e5603d4258842d131a20b417291871e46098695a81e91b51052e0a580d304c204fc79780771e3e09ec7908f1900a23a020a5c0d304ca09a400f9245069e3c8205fcf2f1c4a09f413f8f191e423c7c8f68333065e3c4c05f8d34810b099479792771e4e098c18a861b0392034c042814b1c4a112c2158f2d097a399c7898ec3085910ae0f781f103ca3c4c05f8f1682973cbc922877d00a2443c2398a0e810b098c0a98f131e5e0c54132861b0392052c3db9187269a1e4c7198e2508960214003842a925b3c6413e8f2e91cb1edc9a6842c91533cbc7908bad0d2224b478d88a91e260ccc131826904521474472492d8c4209dc17581c9125a3c4c0f08f1701da05c42258df78a3a3c9a496c2eb02d23c5c0f281e31e5a3c8c18e825d0fca207445648a982d23c5c03388a9117f03c479548a983c63c8c17681e51e5a1d6426081df1e2a025c0e481a106424d9440e86a10c3609a46fe831507263c722b7c31504c608a413486910ff62392292c1c905da12fc2528d89013211ae0078f1d085e186c6fe41f39e5e02fe71280ed017e3cc4292827d1e3247b46f3846b062a186c793844b03e63cb40f58f15117e1edc8c3934d0f260204003888d1e55149605f8f311c4a03b479181c901be01946678ccd0a4a0c548f68f19007e09a4131938500fe186c31b86391e3a4ae48ea8f271d26337c25e8f290ade3cb2292ce2501da07242928f19007e3ac403f4525817e3cc471280ed08d63c9c22581f3010e3cb43c681eb24b2043645f8f14817f3894076810d1e2a07ac79684c1017e072406d80d700ca333c666852504fa3c64790821d23da07cc6f38315066a0cac79386330dd2048c6d08f25256237dc95d878c8a4b3cb42608525062a47b478c88a90ef74e1404c8f1c8a4b3c8c796875909821a4407681c924422024456861b0ede379c49688a91e3111ae31c8de683e703b425e888f1e55043605f81c91c4a025c0f98f270c3e12fc225877b021a09f410e8f1883e707d409f819903e6333c6668525017e38945d6810d821a025c0e4846a817f037c06980db1c4a02fc17382ed05c23c747918f1f044a278c0f681e91e2e3c4c78a81691d9a3c6401f827d11963b6e18a82629d9b47b41d08dca9d9301cc01180e09d8f0bac13b84ad0992130c3508f2d1e563ca422980f11c5a16b426e4ec581e20612754c2e71e620b6c78f8baf1d51096e22582770c46096a760d3851e3901de78981731e2e3934080831504ca186c03b9245011a058c21f8ec120c211747928f2b1e4e0f2425884291d8720b48c3814a9d830404740c195248901de0b98f171c9a3cbc010803900a2014c2398f21069e3c947978f2b089a05cc78b81010122117479384b107923a04414882d0fd61fd41fe8485091648442408f2d0aa201da75dce7504fa3c647908eb9866647b26c7c10306b919760b982f71e3e040432e805308d24184922465d9e4a0f246c741739e5e197479081731e3209ec633c3bb1e3d28ee78d8e711e3e3cbc13a865d9e5e03fc0c8809114763cac22e8f191e4e19746334eb5887e114421e83d71e493ace1ad81a484bf0764033831d118a4a4493392c10022097a462c00b001a2312757c5151e5939360e681cf1b6b3c4c19e8f22975f026431c8f2700d63cbc07180d501a6033c5d78e2501fe3a547958f171e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c54019811d023e31943e28381020e00c47968c8719673ca47be835b1805321e980847d0b3615e2293c5271e5a12e47d58f2898cf386c7934c659896046c78a81d506823c6c034809701863aac0d045279e5612c42938f26975f2ebc625c14b1e55300e51d8f1c975f3cc408d8f1503aa0d0478d8069012e030c5b29291251a054428e8f271806378c792843f262e3a7c7124b65823a046c26084bf1e5a46947934a3b8546414c14e43419cce0d0231dc6330c761ba2456c35705451aa60188264868300c413140c3818600c413180c306823cc4176822686f322b40a643418186041c0188379099613342638f2b1e4e3cb479486a904ce0c5450783411e264da4456d18926d50d0601880c30d52099c6678ccd0236047c1a0833d1e4641544564a0f889239ec71246a986f2132c79384c71e520f342668f2d1e56030c065810700660074012802b199e333430d8f2f088e10a441492430d520d5c1878f7d06ce048c78a46a986f21aa430d84c71e52133479684cb1e4e030c0838031010a0a8c78e82e51e460ea47c283150f87335c7894379818600940158031010a03841bc82a31e3a0b947918265175e3a721bcc02b004a030c019801d0062333c666830f09e609941b3c6311895031682988f706f1030e012802b0062021478d82dd05c63c7c78e80c326860a72061cf1b05c63c7401882a305d63cc42638f2909963c9c1e684cd1e5a009479582e31e3a0b7478f82e91e46032c06280c3020e00cc00e802b06ae0c3c1b683671e2a3df43e1928d1b1a3c641088779007e389473d8e7691e312cc2d2808511e20cc49678f15020e14747938449141e3ca42ad936b105220b492187f51efa16dc1ab87510751283e967803311e2283c518c3af1e3d283e1708fab1e61282e1d88f1693d307746cf83311e4525de0e88d3091cb1884175827704b21f9440c881d1d8d22b61728f1c827f076495c806702963a4c78e878d247a04fc005801302160ba416f8f1b1e3e22b47128dfd0c3618e44468f26915b089403b9384915307640b487fb1d62205e0a58809849e02023fdc1d900ce052c0008007000600fc0a28f190f6e49bc6f3934d0c36223479386391e6212d417692908fc309cc4bb47d19e4e1f4430f8f2e8fa33c9c1e484b1087e1a7e214865da51a211c450456f814613140428e9508c1148626b84850722457a252c4cb07c3021434f8e9481e70b7407981cd042209643f092130fea145479684b31eee177404d8f2923420e462a885b084c3129421341f3810a0b8405fce951e3d02160f983e11c4a02fc21f8f2b01a602140b1808b00a63c942268f2e810b0f8471280bf087e034c0428ce11e25021679584b307c238940b98f17017e10fc0a582611e4e021478d852103d23c8c174831d0722186c6b18f2901363622290c3e11c4a02fc21f80851e36148416e8e7d1e3d148678a8f2b0966052c9a543e1817e3cac127c4531e5d02fe79580bf096607ce7968261021b145479340bf9e56052c0e480bf03e63c5c0868e2507c23c8c0f681e903e23c4c6d48f2d049e4ad43db82c590322282127c24f1e56052c1308f27010a3c6c0e480d302c64e3422e8dc711f23c641628f1e87c33cac0a580bf049e07cc78b80851e3601a40e482e907223c4c0f78d311e590e460428f1b1e56052c174825e849f3cac0a580851e36025c0618f1503ce07a4789825f1e4504360f98f171e56052c0428f1b021a025c000800b1e2a079c0f48f131e4605a471c8cb2821b3cac0a580bf010a3c6c0e48f2f04ee043499141f39e56052c05f80851e36072451d81df03c6389478a8f23012e0ba4991819584ee3cba0a5c0f101ea052a05fc61b04c23c9c05f8e2508ba05cc78b82611e4e3cac0428f1b01be034c21e8d6300420f5c1f08f290946022c04d8dc102c605547898f091e4607a40f88f150afe3cb42ad8bf6817f186c1308f271e56021478d80690392037c05f8391087a358c1eb8f29013637040ce40bf810a3c6c1748255049e3c8c0ca81f3017d0e4630d82611e4e021478d81c901be11647978f2504ee05c40208f31030a025c78a81e913d109860428f1b04c23c4c0f68f2305d207240f38f15012e3cac0f08f1701ea07bc7968069072238942248d3087230984789852103020e42292c44117cd148679582611e26079c78a80970392021478d806903c23c5c07a81ed1e460ba40f78f2d087e34c2215c43f08be3cbc5188f248723034c04842619e560e4478b80f50962021478d80690392034c4478e2508563c8c0f48f15012e1484292934b25224a34216843f04c114962908f2b07223c5c2158f2303e23cb42ee84b101ea021478d82dd1e3e149421f92d90859149679583911e2e12c407a888f1cfa3892290c0851ce63c6a215cf2b07223c5c25880f5010a3c6c1748e7304bd0e4679584b1010a3c6c51d81df03c6389478a8f2301e2227a130c163012104361748f23032a04340f9d21d010d06560f181ed1e2e05a4789417184ee0bac0b8415985464c041ab8c6481df03cc077814b9e2e05cc712410d839207b40f4856f1e2502fe0f181ed03d23c5c0868f12810b021405f8e251cce052a05fc085199e333405f88a91e623c8419982690c6e4ec205fc159010a078478b80ed00ca07bc79681ed1e4602fc0e4807f257206549c28f1d1d2612cc79541959cce) (q (ReplayFast.packedGroup 6 0x664019801d03420c541d4830f21cd068604b811f1e26074c18f8f1f01de06821a0c31f06823c7a18fc11f1e26025c0608f2701860094015808518960c7c0708e950206389478b8f2b02d212c4837431f804e3cc408f8f1303a6025c0608f2700ce030c25684c706423ca4795934d063d0a5e0138f31023e3c4c0e9809701823c9c03380c31e3e03bc25d8321269a0a5c2638f291e560c7e1e68a0f084d0a5e08f8f13010a009c7988f1f052e051478d831d1e463e94796802b004a038407781d30186025c03384bb0642206c019928f0ea216dc2a8855b063d12ee08f8f13028a3c6c14b831d1e46009c79880c11e4e00940158085095a12f40708fb71e590a5e0608f271c363c7c0778296868303bc0a28f1b023e3c4c44f80c118cd009e62580c11e4e12fc0a28f1b0c4e047c78981d3012e019c06193090642484c9a683411e3e38ec0134341823e3c4c0a28f1b06823c841c9c31d1ac10d060608f27097e0a5e08f8f13012e074c0d0c1070186499a0a2c0c11e4e386c08f8c4b1e26074c04b8067018606848c38297115d0306060811f1e260e4c78d831d1e463c840a281cd141505161c98f1b023e3c4c060831d1e463c84518811f1e260304790831d1e460d0471281450c36030c08380ef04e60ec478b8169135a331a1c9c29701810d060a28437003a39e214dc51502b33cac2598f2c828b3cac757814b0066051421e811f1e26076c259815908ba38920acc033028a10f421f811f1e26030c0838159256a36948c38001129105660608315023e3c4c0b48f211e2e056478d831d1bc905660188266828b030418a811f1e26030c083801d0062035425684c90986132c1338f2d1e523cac7988f1b03b6026c0a5831d1e463c846d28163028a022c1d88e25029b05a478b4145887e11740ac8e248183047c78980c3020e030425684c909863cb47948f2b03b6026c0a5926681833cac757814b0066030421e861b09e6047c78980c3020e333c66681db0966499c04b88c51e2a3c6c090863a818305348c3879308ba38940608f1b028a3c7c22c817182e23c920a2c03105360512060c45d1c4a05348c387930f6a484c21f80c306320d0478f80c102890d0621f80c3032a00160028082863309cc3f08005800a095a0a6c11f1e2605340ed8eae829b047c78981070299051608f8f130186041c012802b010a038474a80e302063cac7128f1702d207340a2904b230e00043c9880885372eb493b8f30852f00c476d425d9c4a05c66688f2e804f418c013415982e23cba08fc11b1e2a0e4c793811f03ae38ba08fc02b004a021418c80e102b23c5c6db811f1e62363c78f84b5114a038c14b8f2306823c6c08d8f15012e12ec14d4159823e3cc45b2811b1e2a072c25d825d1e5222940158025010a0c6407080e306823c6c03480970186041c019803103421f1472981591e3912ee08f8f3106823a6c78d4393823e3cc4452802b004a021418c80e101c60d0478d811b1e2a025c0618627097e15a478b81cb19ea419212ec11f1e6222940158025010a0c6407080e306823c6c034811b1e2a025c0618107006212ec12e8f270c4e15a478b81cb0342146472987c51e5a0e4c78e456981c605cc6db8e6b1e96389212ec25d0ea2047c79884bb00560094042831901c2038c1a08f1b00d2046c78a8097023a030c8d28f2d03ae22b212ec11f1e6212ec0158025010a0c6407080e3052e3c8c1a08f1b00d2046c78a8097023a030c083825d1e4e05748d283a91e5a0d5c0eb92371ef9097608f8f3106823c6c31388aa823f28ec452802b004a021418c80e101c60a5c79183411e36047c08e811b018600cc6678ccd0d56186c31a8f271e5e22ac7948c87260211f48368569090a4d4479583150962111c26c89af04b922ae452802b004a021418c80e101c60a5c79183411e36046c78a80c3020e12dc2938069012e075c45581a1062a1f141d483571ef928ee0158025010a0c6407080e3052e3c8c1a08f1b00d2046c78a8097023e030c01987510ece3cb40eb8c871e5212e4456c55b03421fd42db48a580560c641a087f19e360cc618b8f2e86330a5c79183411e360c6471d88f51e3d0c6662583311e3a046c78a811f06323c9c26484c309963cb42bf8f2924aa3cc218ccf2b06823c6c62583311e3a12b4034811b1e2a025c06187f11e6213342638f2d1e52075c50783188fe3085c256811b1e2a030c00e80270c4e1f94729934d03ae229479683cd098a3ca2198c2971e461fc479083311b3d1fc63f884c5006200a415148a5895a0354214888d087e38940c0808a8fe3046c78a8097018612b41a08f1b00d206843e2810700623ca415183571efa149e28c8f2c872722b47be429782363c5408e810700620e045d78c650f8a0a5c26684c719663cb214bcc650f8a2ebc625811b1e2a0e041a08f1b023e04740158031199e333414b861b0c6a3c9c797831718060754061810700660d6c72981a5096e154418fd3011e510c5e042827504ee3c7c74a8e24852f31943e2811b1e2a07541c0811d020e00cc0188cd7052e3ca451d917f1e3a1544759429780662ebc66b8c4b02363c5404b80c303aa0d0478d8069023a047c29393090fe231949b287c50702041c0188ccf1996333451d86ab1e3a1d443b0821706b60e4c45286e9052e069418f83170bda19f49344cd78236) (ReplayFast.packedGroup 6 0xc7c7259380800b01a47938f2f01e63c6c31180bf1e62008c0b98f1700da02140028f1f065a3cac0708f290962111c26683cd0d3e3cb2002cf1b00d23cbc011806d010a09d407080051e5505fe029924481e73cbc01181731e2e01b404282691bfa09946f38e4d1e3a007c78c80f301c249140468163087e05cc78b80bf1e623cac2668f2d0bba052c25684dd10921f540ff40f3813201a4793806b1e5e038c0808f1f1e560b6c153827b0962480a034c0f300d2091c78d40699e5e02fc79884a51e3e01a478c827b03e6212c3ff80ef266501a60798f2f017e3cc42528f1f1e5603bc0b98f1700a2379c78d806905ba09d40f9884b0ffe05fc78981cd08ba358c0478f2902c612bc74c41f381e63cbc05f8f31094a3c7c79580ef099607cc22e843c81e73cbc05f8f31094a3c7c79580ef004601b4013861b0c723c6c16e827501e61ff440092c11032096410782111e32014401b81f387ae0f7c7928f29089a275a079c1f31e3a02fc79884a51e3e3cbc31c8f1b04ea0b7430d8f2b01de05cc78b817f05ea3c4c152829b01e63c6214dc051268d07ce05f8f31094a3c7c79786391e3609d416e861b01de05cc78b912b25821ff40bf8f13039a0a6c72940bf9e5e02fc30f8f270c423c6c30d8246817f3cac05f8f271e5e0bdc78f8e7d017e3c9c79782f71e3e111c0a581731e2e117c792811f0fa24a3479688470ade275c79440bf9e5e02fc06a84c31e563ca46f98f1f03e610d43d284691e4a128c6e0910f08e611345fd41f38d2202fc7958df31e3e07cc0b98f1709923cb42ee84c3071a439434486850d0e2c4463a8c4918f608cc2f8848b056d07ce0b98f1709923cb479585dd03e62aa41c6d05d0bd507ce2618f291e56035479784350f4a11a423984a31b82443c54940bf9e5e008c0368027017e0f8478f827504f63c6c78c8051043a00dc1eb83e3270d02fe7978023010a02fc78d8df31e3e040494240bf9e5e008c0f981731e2e0e4c79681d1017e3c8c1d48f1f01de0e342a943a987263cb405f8f230eb21304797802303e601b4042810114d63c7489587e5103a1a8205fc4c11e5e008c0b98f17010a236c05f43939e5e008c0f981731e2e0e4c06481cf03963c8c3358f1487273cbc01181f302e63c5c1f08f1f01de0e342a98f23175a274a1c6c0691e5e008c03680270ffa1fe49608cf104b24144794820f1e320f7c028803682ff05cc78b80270aa63c8c790817f259d0d0616e84b1088e188c7378847251a4b045ef432d898e3a5218fc1731e2e1774293411f8962110451640059e4e3c6c16e806b029612b471b8f31098e13347948f2d01360f345079239004e02140e881db1e2e3c4c0b98e2526d620bc9a692130f2e021c0028163023d0c3e0e88f1682f30bbc79884c71e5213347968a0f079a026c035814b095a08741128f191e3a0b6c91c825f02f1086e78f80ef0996130c7988f2904ca08741128f191e3a09ec10d425f83b607746da4247999e3334288939d1e41089e0428183250906860b48e84830709a40818f171e560516790831506660cbc78988a91e45047e18a81608187060c0b085130a3e0cb2060ce711e2d01de45f8e24805748f49b540278066030479380271e2a00ac25684bd096e3cb47948573260100ae795802b01863c5a015c0c11e4e01dc78d8e6b005600940a28f31048e3cb49db8f1f023e05cc7128e731c79047e0a28f3100ee3c6c1238f2d004a00ac0618f1702e64edc71282731e3d030e0a28f310342312c03b8f1b01823c9c08f8f1300ce030c083801d039a223c6d292911c4a058c946830e828b091c7968c4b01823c9c08f8f130186041c00e802b010a051478f8f2b044e3c5c0e6888f1c4a3a5408084c5248a3ca40b1809b1b49089e0a28f1f023e3c4c03b8f1b1896030c0608f270c4e097c18f414581823c9c03b8f1b0c4e312c08f8f13018638ec0a281cd1e2e05cc7128e311e5501de0138f150246048408f8f130186041c0188ccf199a312c03b8f3106ce0684133831524ce07647508f2280ef3cac0608f27023e3c4c083803100ee389422486a90c3610b4416918704c60c547b4822680ef0304793811f0062098c797807705ee3c7a14bc5db09ad091e01882471e363b6c1238f1b052e047c78981db004e3c5406181071896499c04c8f1d06da40e214bcf2301823c9c083811f1e260a5c9b487b7269a49bc1238f1b03b6019c0618c4b24ce3a4c2354297848e3c6c18a811f018216940138f15024600c471f8266848f312c0608f27052e3cc431382471e3e047c78980c304be3a9a14bc2471e3e047c78981db0186041c62581a124ce0a5c18e8f17063f0ecc79141a1804e3c5401980310132026c78e81a11e510a5e1238f1f1896047c78981db0186041c6d2926707264e32123c11f1e26076c0608f2700ce030c083801d01de0a5c71281731e2e091c6d2832102c64d34187c42b011d091e01880991e3a0a8c0138f15023e3c4c083835706da3c8c18e9369048e0e3214bc0ef023e3c4c0ed80c11e4e030c13982039ce605120d0c4c7054606a4980414599ea4dfc217402781823c9c08f8f1300ce030c04b81d3028a3c6c18f8f1f052e03bc30d80271e5a12f4837832102c64d34216842f087e00541e482031e4a09cc98b8e24804f03047938e1b004e3cc41a08f230ece00ac0128085023e))) (q (ReplayFast.packedGroup 6 0x360058f23000e3c4c01580d1004e026404d8001001a3c7479480bf1e32087c8dd8f25018201a43c6924701e647b478d40f3863a095a060c0051c4a09cc1318f1a80d300ac07180051c4a009c042815900fe36dc03440bf8016001c7898f23000a389413c80bf1e360c7448740bf8ef6002e79180c11e3603cc08f8f251e56009c04c8f1d044a026c794802b01a246ec78c800b00020c540038f13017e3c7c041878d24b23da2041c0051c4a09e401580e3049e020a08fc0f30016000418a80071e26076401580e3000a389408f8f1f02063cac78b844f02d22a3c040411f8056038c0028e25023e1e543ff8f2f04fe0be208fc00504b903ce0038f1303b200ac07180051c4a0194085878d1e5602fc07981711e3d03ce0038f1303b20014712802b01c603440678027199e333405f8f1f1e420cac19a80f31e3200fc13c824f030903ce10e8da0817f00ac0028e25020602fa060c02b000e3c4c1248f2301c6009c0428717113e0d3478a83090355001e00380c11e3503be2ee85b4800f399c003802b000a38940608f1b03061c4c07740c19bee030491e8f2b000a389422484b11ce610b2077c0c1247a00ac0038f2b000a38946678ccd0306186c7c685231e4e3aac6c940c18056001c0028e25199e33340608f1b03061c4c28991d504c63a44060c78d000a38940ca802b000e040c78b8f2b01c60014712851d0a323c9c79684490962074404380f302c60ba479088f11e45001e6fb80070f1a3c7c0778f1b05ba39cc28c80c11e59001e0138085000e389c0b040079e3e03bc78d83150a4e0b740028e2504e600ac25e80f303a23c5c6db8e6b00ee0c640038c9b0fc903ce01580e3040503be0158005004e3c840fe8104818312f491e802b01c600147128065085a10bc224800f1b6e0c3c085402b823e3c9c01580ef0992030479640ef823e3c9c042814c8057052c78e80a1023e3c9c039808501c200147128065005603bc0798f1b05ba047c79384c31e5209cc2648f2d1bba4b0a0a5cf2b0296047c793802b01e63c6c16e80051c4a09cc07780650132394c948861b2572056479283d702f23fb49008f3082f30014712802b01e63c6c1398f2b25720564792811f08b23c9a0acc041089e39d20a6cec91e5d052e0ac810d023f3cac01580f31e360b740028e2504e603bc22484b11ce61dfa079c0f31e5503060608f2081e701c401582ef000a38940428f2f004609fc22980e101e6086c79382f71e6205e426684c704ce3cb4794831504be3a141bc936b00064d343cb807681e73cbc01582ef01e63c9c31c86b481e7186c0028e25005609fc07782f71e62131c7948773105e1ffc9c482fb1e3a0a9447b402b9e3e00ac79740c193d2076c78940bf828a3c5a03bc4491ce901a67518f1680570014712802300d2186c07980771e36089c6f38c4b1e3200fc1238f270c3e112c7988083098e1e340158f2880ef01a401180850c42188c79882d31e4d01a60028e2500d201c478d827712463c8403483af000a38940388f1b04ee01bc45f8f13004e0214791935b03b23a0c75180c080d3008c0028e25004e02146678ccd00d201dc13b827d01e63c6c78c8f21250a47b410e8335266e12b419588bf1b423c9422880bf1e4e33240d08d34817f3c947918f310992130c21a8f2d0ee2128c24589d480ef01a47988023010a01dc78d814d01c101de03b806900460214942843b1e4e20f479580051c4a112c0118027199e33340a580bf1e3247b410e87151b423c9408f8041269a1e5c73a40778046001471280771e36089c6f38f19189602fc1238f2682e7475413240bf800a3894225803f095a336203bc0691e620014712808505d605345358f1d00ee44ac923878d02e63c9c25f80be82e700147128eb5000a389404180411e4a0f5c22c843c829b0bac0028e25095a312c05f8f270992130c7958f2d1e52114c71688e503ae077410b8f151e463c741b68dcb04223c6205fc44b0efd01a601180051c4a021479580e10296114c25684cb098e13347938f291e5a1dcc04d882f251a4d349098797017e03cc66f803f1e32379c0348f1a81e70014712827704fa3c6c6f38f18817f008c79580051c4a131c79484cb1e4e1dcc9a68797105e484c946809b099a3cb42568453029601a478d8637017e3aec0408f131e420eec0a640bf800a38940138ccf199a000c020803f1e4a3c648f6821d1b420c5419d87c280d300147128027010a09dc6eb825b010e3c8c18a8ea307663c5a002c08500da3cbc01180bf1e62001403486a501c101a6002861b00d23c9c05f8f311e5e008c0368027199e33340808f1f1e5612c422380f31e3618dc0b9827b1e323c8402891ed043a0cac01b83671b420f1c1f28f2508523ca49468e7e82e7001479781011e3e3cac0348f27088e12c430d81731e260c7c0f941739e5e040478f8f2b00d23c9c22384b1000a186c0b981f39c5239ba0b9c005017e3cc40798f1b0c623cac0808f1f01c6186c0348f271e5e05cc78b8ccf199a176c2ee8f2d03e60b6c16f8f1d1e464e1471a8337178d07ce0e68447096201ac961923d0216003c21440f380d23c9c7978f2b088e12c40808f1f01c60354002861b004605cc78b831705ba07cc1a0400580d23c9c797802302e63c5c0798f1b0c46001406a80e302020c5c78f8f2b06820b74258844703e7) (q (ReplayFast.packedGroup 6 0x25f427985330b4e2d9c5ab8d591732193c37d859d0b2e2dd45c083f10f0e064a2b8c98112fa15c427985ea8ae3082c2b845a78b3e15a47af8571840a4f420e0c5710dd613cc3949231116622d43e488510ade169c5b3856903ea08242958a2716ea04ac2c98f8f03822e040cc8e8a8b4f12142ca87d9025a19fc8c886f3172515c62998b570d0a1a1c3448b9316ce2b2c1f986550b4e15c4459887f2495169e3428b930d0e2d9c2998b5709e635645cc85ef13ce209c45c91d08ae32e8437c86550e3515be39a87331f064b345a381a3170115a62cf85ea8aa72d5c1f88b9f0dd63eec4da44f389e61abc29a8b9f0b4a1a442e1824b1741149e0968d3c8a4710448fb44f38b862e843428b930d0e2d9c2998b570a6a2e7c295895516e913562e485c7236a1d9c994820b078513463798493062e102c37186dd0dae17e44d08461047a015c25584a30b364682042c37f01090d2e1a58160897f1bb43778c0889771bc438491f08627047418944a58d06385a249c40b2011122e9e486b688e70264965414180ba050217cc2f913fe3cda235d3e5193d10d602e850b267110ae2848136885305cc1a443e5a106409c0b48eac87c716a48e043e18dfa1c72187c399061e3dba1d4c4b109b10e4e3488d2a871b1a4c93243798b1a36421b0c34f23a50d06258888e866b1b94186830b133a4022198c10326e50c7e26885ab22890c6699092eb26510c5e20593aa861f0efc1de93b70ed50bee8e688d5101a217492e8360828b13140a242f5835606c40f5857685d70bac17a8a9285f302944ff9021055e40b217bcb4b07ee2d3217aca8105d60fc454242eb9afa2a02169c0fb01710b3e255859b2602128a15bc6711c120d7a153c37f0d124eba14dcd3b1c25045608a81df0359097e07d825d80aa02d2053c0a70a5e2e8a053cba1014e09742d08b6a84bb119c2cc8b84814f029c2968b5a83ef2a3432b8c26814f16845b586eb0b32267c2c0867b03ee134c0538dab03f214c451e41f78cf61674375858120022aaa053c599133e141c2c0874909a6097432d80a70caa17b43088ab0814f134c12e865b0c9e19ec3758d050cf602540538dab0fba35040fb81b71072178433785a705ce1a8440e892b0641097633d86eb04ba124c12f86bd0e39097e33d8dab036e3db212ec67b0dd6231a12dc5a911dd09661b68570849f0144047424783e21eca113d1f327b908963439150843719e48184203840643b4863826f1e21080e48d8ebd04fa42920fecb7d14ba2b0c3f38b7e83e72c5c6bb8395023637f41a641a18d1242c20cac3f7099d060e20983d082f31b048aa41718a3a0d220a6c68f059e0b643a6837d226a129a0a5c4ab094e05161ec9300827f23dc9e3411f8d121ada086c03311d503ce0958b6c8197028c2628dcc8017002c7bd8f67054e3dd2060c74b077902fe0ef93b8810b0bfc1de408389d61be428683eb221901fe346861680f30a2c7ff40698702452201cd26118f100ae37286d70689009e25981dd0215004608a81ac801b013c648400b801643cc15590b480170abc15490ac800f03d46474005843a379c11f922f23ed000e002831500d23c6c0038f13000600ac8f68f191d523b02002c0071e260014712800d1e2e05a4001802b01c6009c0088f1f05b60b7c0058f1d1e463c9c797844b273e37543c689131e2900460348f1b0006001c789802b00f23c8c0088f1d1d523a72008c0791e4601a478d8011000e3c4c0028e25001a3c5c0b4802b01c6009c1128dd51e2a232c01c803f1e320ae411e407980563cac0348f1b0022001c78980051c4a003478b81690006032c06380e305da1fec798807f0f1a04fc26a40699e42000c1748f2305ba28c2008c02b01aa033c3f8800d1e2e000c06580051c4a01a479182df1e3e3cac0a28010801b000c01581031e3e0b7c79182db1e3a0b8479882dd1e36032c0028e25001a1e843c6400d8056040c78f800b1e4e000c16f8f2305ba3c6c7348e9c8017000c16f8f2305b63c741708f3105ba3c6c72b87aa8007000c7958e1b1e4e12cc75740038016003478d800300d3395c0028e2523da24b2001c00b000e3c4c0028e25010600ac00180071e26074c78a800b001a3c6c03c80691e3e038c0028e25004e375478e8e631d39000e005800d1e3601e40038f130056038c0028e2500ca47fc001803f20963c6418a91ec80f3009c04c809700f1003600580051c4a001c789800d01073c840b48a0a80f33c546ea8f1c801b003401580e301063c7c03c800d0056038c0028e2500fe02fc0008084817f00ac0038f13039a3c5c6db81db1e5a038c0028e25010e39ac086408581063c7c0038f13000a4504712408391ea002a034c0071e2600ac0818f17039a038c0028e2500ca21e2006c02b01aa033c198400b800e3c4c01580e3000a389479181d9001a3c7c0818f1702d2002c78d81951d05002e0068f1f00163c8c008c0051c4a47b478c803f0056001c78981031e2e05a479581d901c601949c28f1d1d264ae440b400d80160014712800d04f209cc0608f19043a3c6a006c02b01c600147128065000e3c4c79181d9001a4a44960926f00d23c6c18e80f300223da2034c00b000a3894034803f23da3c62034c00b000e3c4c79181d9000a3894032802b01c60034085878d004e02148ff8ea31e2e36dc8f680831e31) (ReplayFast.packedGroup 6 0x23be3df8cdb26d50306060932b078923ae2cf86b7094e03f441548e58b220fdc2ba81949057129c41584a091b7236c62886831631236e340867f1601232e31d889c918f07e45df41238362482489881230066037c21e8528918b1bb4159414b8e9a1d2c0a548bf83d64822456c4e10e5e349a455c52d026d18ee0d88123006618ea452c8a516aa196c531463b8e2e1fe4904913101be07ac93e81e90c7610f2438c0eb10e122a62f9888485f716a417d48a58ca24a1a44fd01716f1227637290ea911f47d491245618b26068c270856127210bee0d1858905f521ee8d589e081e703cc50f487990f2285a438c48910e121e60958b3e90e312bc2ac484b945204ac5bb45e59eb621cc37783f109a6355c2f281bd134520f67e48e4104fe3ee2419cfc926c6407a417c6e5085117fe48c85ff035518ee3a387410c760d3240ed38f0a190ba617482e52195205e27785cd1c021c3c3b6916303d22462404c7ff13d5200674585b9195e17aa3ffc5191976346a3fdc6db0da61fea3fec5d51b711fee37086e71bd10bd617a857c8ff304840d844ff8b0a13fa0f9c30d03e50f9e1f38faa8fe3162c8cc47e5888e24123f0c6f511391f4623c8f908f8b02649d947c384e637623dfc4b7213d09f6229827c8a4b12c4292400d83160032196c0a306591eee2d0925e8f6f03949c9447f85fe11fa3d5c03b27511e8638992e88c6f1a2431b47958b3e3d7a3c3c5991a391dfe38793ce80db01b49a2477b8d124aba364c6ef0d911dce2c58cfe8d5316446b7466b8e662f1a31bc37f256d18c633c915c8bfb0dec86144918b0a12422f1c585162515c618585fc8adf1954556455381f63392271c05b2391134624c8cc284fb00fc13e8e7488af0eb43a744558ae645fa212d03b2239096e2c683f71a9d09562c58fc30e39070638184e2833707045c5863103362e4c34284730d22109459b8255173e096c5ab853d144e14bc53281f900fa2dd4095816f0ce61eec3df83eb106a21ec80489df0bca17b45cc844d1109096e12a8539173d095612a8fbb03822e2c5d08457034219ac2128b370e0211cc34886310a76289c0fc825b1a7a2e04096859b08a9115e0e08b8b04aa2e840cd8b930d0a1bcc2b7863116ae18dc5c0845715960dfc3a7859b16ce13441c092ff03ea34cc89444d188e61a4412a91491741115e5ab863717020954335871908aa2d5c0e08b8b0b3616645b38b7509a6154a22ac2551742109459b870108e61a440cd8b930d0a1bcc6dd8d1b168e066480d442583822e2c12a8fbb0e162e7c37584d116ce178c5ab84d3084a2b2c978855303f22dd42988a26884b1c2c5cf85e316ae18dc5c0825503822e2c31884d116ce134c277866b08ae0a9c8948b751a8e21d41f88425106615c422a45e3834226044be819b17260cd42688b6704aa2e843858b9f0cd61bac239869103822e2c7dd86f30ade18c4565812d094a02ac3f188d50f9a4eb45c08bc71eb24fac0cc81c30a761aa2268c19b17261c2c5cf86850bc62e0431b8b570342134231bc1c1171609545d085a90c6d178e12a819b17261c2c5cf866b08e61a14379856f12fa26042cd84231b760dfc9f385e28c6f11cc3488255174215c448145e389de1c5c3798d1b0aee32ec11a8d4513d618bc8fb90bf00be4a02239c19b23ce2e4a1afc2651bce17e4309425583362e4c12a91e685030c0c6ae42558d4e26044be819b17261a1418c825386061ada0cdc281173e18c44be89810c6e1c3c9e7825304aa175c8da819b159635244598cd317321a8c35a419b8c6e1c3c9e7897d130209542eb91b506fe066c0fa83c10ece341a12ac63704a61c3c9e78281173e18c44be898113e635647b7876d274a2cdc5cc8b4707021bf43248cd30ee60c1c38e88b3159619fc4068b6706be0a0c17e42538e1e21c46878fe683370a946838281173e18dc3bd8b370dfa1c3c9e781c1171618c44bd897d13021a4435183191732038c2f7864919a622cc45c88bb101a20d442b862b0c52178c12a8253097a16947b7876d168e0e049c88307033611cc1af477b83822e2c1408b9f0c6227cc76885a50d46178c5cc8875116a334a31bc281173e18c47dd8ba10df229946b388b31a920684565445783822e2c0fa81f91c1a0d3c51342818a7a29943bd8b990c9a17bc140863103822e2c51381f90a722d5c03e845716ce3de431b8b748ef718c43bd42818c620a043bdc89314ca0d4c51381c1171607e429c852f16ae2dd403e863685030a043858b3685032e642f78b470ade07045c585390a7a2d5c5138a650ca607e403e825105022b2c1bf93e108ae2d9c2d0859b16ea2efc5c0445789a6115a3b9c6490d021c723b8c5d11925115e82483f308ad1aa60fc8a268d431c1c82f91ed1eb919ae2d28ba10df219aa34fc1990af919ae318866b144e2e847dd853d0d3d19ae3188ba11f7619ac34fcb9f04961a4469e86770d5d19ae0e08b8b0a722d5c532852f00fa2dd40fc81c11716162c2f188750f7204ac0b7463787ea04ac33946318382163c5c546278b12068c91345e1825638422dbc68f1a3116d62f788848b571bcc7f045a79ba23222279c4c70fb507060e08535173d07062998b5709e63eec0e085810b3a167c2cb8b7516ce2e041f884e11c16068409641c18a662d5c0e085718cb629920e0c4f303822e82279c5711302)))) (q (q (ReplayFast.packedGroup 6 0xce6004917a81c300240704037801200da159c88b110908460958a18802f005c10887050ee21bc439882b30b3613bc2e689ef206a356427b857f07ce46c423e84bb0a5200cc29e833911e90ace159801689ef07a40d584f70bfd084600b8211097f166c159c5cd0a8508460048b3d002e12fc0398211138e30245fa8c0f0cfe16543ee8c0d0e1e17343bf89ef274a356434883031816139c10d86490e921d3414593cc8423005c2c9855f16a617346ac8073097e13fc3ec88b5042212fc0a18c2f0fca0aca108ccd317fa307454386570421157e00b85bd0b2e150e6ac84e689ff19fc33c8bfe89cf1c3c40444cf995215ea239c68f23250fbe70586bd1a790c8e2e689f284b71a3c8b042118b220fdc12d86bb0d7a24c42674017969a2cf400b82110e1612fc5a98687132e2d3c29a83ef14ae1384039832316a90fbe5da88c70a7a28ba191c5ef060e1c0c128864d1bfe46b46734211969a068425f8073042234fc1918c1318322bac34087d9116a334c60a86a31da2450c5d9432396b212fc0d08b3d042234fc2708b5307f20fba108cb4f16b2005c59e8b5309c212fc1918b290dfa084410485690b4a15846ff83810bde1ecc5aa42119432381410843238012068c343899313e63b4423a84d5014a0d3c1918a1887df01cc1f788370c4d0fbe03987d90c4e22d42d28cd31ab22ee461485f107dd1196059802122fd0fe6340867915e10c8e2c284ff02563592108c1a309fe34dc9c8401796962d3400b8b5304222d3c1fb859111ce0c8c3858bba86471384039832318521a8c23943238bde0c1c38186c884232f4c4738bd8802f12fc00b8bf517ee13845fd8bcf00e608446ac85a517fe19e43134211980216145fd8bfd0c921bec5ff86790ad9005e20c84bf0a8619bc00b86a31ab21ecc76883812456084460b8c05176616441838d071bda2baa108c7b307021a8c7688587064630345d8830704210c8e2c38d590b4a1a8c2708323185e119c2af88611a0e20e44a7432389c20fdc2c38d590b4a1a8c76880730646195c68392151512119c2f8855f21f2217c1458ad307df0c1c37e886a86471a8c768870d0db22eec37e825b1265005e3378017180a306460a85ef0c921bec12d8c110a6e239451a40178cde12fc2c38465181a303c60586490df6005c7688bb1060e32dc1c082119bda341c5744017981a17c423389c3138a19fc348890722ae0fbc1fc88971042218c6b686290c56084419184e7002e4d3421384bd03463cea191c58700e623cc191446580e613843028c2f185617c437b895f0d2218747688d07177a2bcc183909508c9257e2f884670b0e01cc19191570b4a225c4f98bbd060e1c0c43546f78be213841fb807313ee1b6443e86f70e221e041838bbc8c0b1f4c27086050e1e1b62302c3f70cfe01cc61485ef0df6181412d8307183e22045dd47d38cae1924543466f897e304c6048587184619bc61086a30f663b441c08bb7060e341c507466f88ce19ec2708c2500e617cc37d866f0d223b445db83070fa620e433a828b1a0e2bb2337c4670cf6161c03983230cde169444b89f310d60c1c5db494f88ca2bca499d275183d241e23389e68a872f545e98bd107ee19fc2a148f390d6169418389f31761239e233858707ee13840c98855109e20e442d9157235a157a36cc46707ee24cc90789e68adb01cc38e42278df61c72039c72900e61cac618416d882e3d8c2864143981e49b461240738e5a01cc3958c1680e717344188072826b3dbc36586d907321dbc1bd8ee710de06a40d385970aee089c343856c81b74b244f540d18b9a40d2039c72f0e562f62038c68722d500661b692088013002429c801880df0f241fd40198032241a012c68712590066004853b11ce0064299816d12d6058c1aa852d004a01bc4a7895f118e2592037c52d0a6604d4039402580e201bc18483950699006629980db01a2009400c88f302c614b40a148f38a76239a09ac0d101b608342d2896b1306387409a858b155904d60128019026a23cc0fc8e02955b348c8e088e680e701cc03791d8955705a40b28c9c91cb04ac4724a8f9fb2391c1378fce951b16646a64a8b8962109a540c67b0e392996396933c947b02f4040425b8cfe096a51dc5891f2928c6374836f27310c3e1bd839921fa0c3a516c20707891f963f28a2d18fa19646154a2d8ca6193461247e595162abc3258ab28c8b1f9478586452279289e37286db0dc21b9c7c68642941f308c6f68aec8fcb368c3f28f0094170c1c59849ff8bf2087430943a7874e4baa18cc319264232da4f4c4891111279e4fb8d5f22ad1e461cd83be8d9b1b343c849d793ae06ec0db8fc493af000c0da8f60857b0af46bb49d58e861aba4e9ccc325ae167c20049b5813e41fa366c6cd037a06d479e498d9f0206f48474261883e106c3458f5c801f26340078260935f0df41b849ad895e122426b9325015913d639986e909ee13d401b49a1825201ea4c0c4b509b925f67c081bd1fe10b8e02b824285271ca43978bf2842f085c171829292f725ec0e981cd03b2411a4bdc97b0396075480c497ba022402a4aac4c708f925260509178919b025c466436b83d20dac48c492d8dea2e9a495c39912470dec1b8491b80521e1a489ca69121f08cc56748d791ae000a482c1ed03c20efa47ac1ed02c123c604c82db2521) (q (ReplayFast.packedGroup 6 0xcec1a34039827e1a1c35b8303004a1abc352802301c20e6c21b832d277a1a4469f85710b4a092c4958039138e405c69191c08ae30cb40af90f114010cb627785cf24f904fe0d0832d0ae20c241ca862d0b7204fa316c02919620cc22b8c571277a2fc419681a1127a14cc0fb86f903050e4e37587df113223541c0862d07260efa4afc205077e1d342f5479180461ad482e83e7040a17aa2b8c32d0b2e32c42dc91b121e22002196c025277a0cb42b846c9804634ac3c886c8917b32ec9f5432d834224f401293bd0e32008c2a7843709de0cb42d285190b96173c1f386b512be1a441ca8bf104960cde4958039202e3482196c4ef0e66068438a832d061235dc01487b1126d0cb638c802509de1c542a784370a5249f4878833708c21ffc0d5874927d61adc19686ae866f009420c8533066d17ee2c9859523390cde01293bd066e15c661a81a1127a31a45cb865714d10cde01284190342116419b8d7711ee1ec497e4337804a13bc20c845904d6008c2fd85190b96173c1f386b70e92257c19b87a10ae10cde19b88bc92bf2f0c9ac83bd065622f22fdc02509de106422c826b0e2a49f429487ff03561d249f586af07b21a9423e40258e2a009454685fb0d0e0f448e186df0dc61b9c4af45fb83420094546893d277a14b40fb86f90e52060a198c309072a04fa012c025034214b428383310d0e101435b86af06061a94980882a866306849de81f70df21ca449e81839a7a060c15ec65b0caa2982012c52d277a07dc38a873309d6166419885a50a2a092c3488d2b0d6a190431e86af004a17ec15e938f0ae3484417a43318b321ccc37a8d4b123615c42f58205195e0cc49c745718f0e0f6427593170e2a15c44f191b108fa14a435291c68ae31e1c1ec87330dea13ac2b8871500461a1c20986af0bfe13d401b862f21e1278e3c384eb03424ef40fb871508fa24f48d886a50a52190419986f90e52444c95089331a7904fe58b8d77226204fa4e3ca110cae29024e2c3e70d6d270e37a873309d61ba24dac7750ea522f645e86b4926f15dc3a286e892572a7432b8c6291a30e84070433b8dce0cec29442d786fe0b5a45ed2d106ce21de3a186b690b7311c32a893285c70b4417182d483ef07dc32d86551561216642c819a86631a1c7c383310ad1207637c85830b522c2240dc9f3099a3b42402c72911a11fce394872b19011fb63958bee8d8f0e0415b44ff82260d22260c58f16a10c962c9859517e9085e5ac819f96521a7c0cf8d25116622c44068b3d070a4e442b181a3169d067e34f8b290dfa349445988b1101a200c59e8385060e35d48a488bd064a220c7ff819f098213fc10b86618b26163c603421783b61bf403988051a9219e410b87ed24de4ad40b1854e89ff20347ff807318123d6c3308c2289833494459880d1ffe220c0d18199060e22c440186fd070a0c946ba9149098222f40ed85a50bb62d4c27f85971a3513fe37e807309fe20146a48679042e16c440d87f28d8b178c6a981b521211a7e00b8b5a8c4f19e49ae4607850611fa2b1c385228e202c43b85a5272206646a544ff8b26162460240c5861207bc0f580c50699012e898834c802f005c297804a851f0e641bd8711051e27ca025c04b16b1139618186b287f316642be428fa78235da025c04b002e3de41bd89b507321ecc0d0828f16a624cc03986eb0fb222d46698b54851f3de437a859d026a17f414787a9035a004440e428f87320dec39885c927861dbc65283c080972d4c02583f916a6012c398801706fe009427f404b80960a3c4f985cd169d0a3e025892b16a61bac00b8073051e2cf45a8858f1186202c5948307157a2d3c2758599033617c41458d4106ca118c34f428f802e0a9c5a7404b96a61bac0398b3d13860e744f98ed10f66169434889c50346162446187dd0c4e216c40588270d8a1b1c2b183650136012c7a6819a80971b1449b8af115de0a3c79d86491dde13940258606938b0e744f98689134a122c97f49c3967a2d4c37580730346162459488c310164e441c087b3234e2d524dac677002e1cc449684ff002e19dc398892d17f619ec611499d8b1e1c724c1c651184125ae3878d08910f0a2c443496590fa209444341838b1216545fb4125824a060c01b44e78b9a139a4afc5a10dea1ba489685030941253e2ea80e092930e7408786d892672d442c68b4a925714ac00b48e783d6173447348f38b9223cc98f86b0802f005c48fc3991d2e0dec387877f10624bac1f385cd07820e6474b837b091606843a185fd278206b4188892a91e70c0c47948f586060c663bf831891e70f9c358926a91cf32e40d68311214104d62de813491cb03f405c400980122522463c009136913d600484f4861f002418744e38012138a060c0090181223e004888e8b4f00242d344d580121352245c00909150cd6004833481970024065488b8012247a435c00926f50c66004831890c700248dd4861801227f242fc00917d920de00492808ee3002468f470d80124f2a381c00927491bde00491da8db3002499046c98012498a358c009265119be00493b68c570024963462980124b4a30ec0091889181600491ca8bff002494a4495801212522c3c0090d6115b6004899c8ac300244f1455f8012373a2a1c00914d513de004934287ab00241ea44bb80122faa1f3c0092369) (ReplayFast.packedGroup 6 0x4c6419b84c71962123c19285930c9e30e2289d0bf23c242fc34286b7262647dc02f87170bea0fe43798023068e18a467188ea891f04b46344005891e181401280050caa1fb421987170d0a06846ae86af19de47846f38387098e15c42b785130fa51fb601286850f16037c06a802308660ce487847d38de6008c8c0806d0ada11823c5c6850046186497a856c8cab009430287148ae3008c19a86850f1619542b847158d0a4c62247c0250c0a00141a7868500460cd42474605804a00140d0868513be103c85f8715047a27fc49f456f8eea3572281c67b0335138e059931325dd0d1e342900917ca184a19dc5030dd10bee90880288447478c16a40c38bfe325a002c0250d0a21ac42d80050a0a088c38c86f30a9e4c34274871705f6138c302878b1182057c0ae833b0a0e183c6dd87ff1342030a19dc6f90e52009434286eb00461844546850d0ee2160411d83470d5e1a44125856f067634f43288af90b5230522b7c65b0c9e15bc2698a94868f1be439486eb068e0cec69e865115f2207460a43478cb6193c1a3856e8f17008c3c5900900be17fc3e9834c8f171b943c5460587020ebc985914889c71a1437986190c26141c36e8c8b0d6d0bee38b84e9004a1a1498686f30046068444c815d0a32147445582fb0a0e017c3078dbb0ffe1f4c302812913690bee0128685261a008c45581a1246a1bcc37586110dba17e43b884e30fda1d7c2868381072a160446a833b0ca2307460a82fb17ad22662b89235113121ae00280250d0a0684435433b8e5229fc5438a8906762a0a46ac65b0c9e15bc53d82fb154122ae01186190c26105c3b848998de6186430985030dba1b9436b842890d70d3c24786398dca18e242dc24f262e18623f6c26506891f4e342835e8f17379c1a646c9880e402232ac3af1ab918f61679137094518e691a86128447088c38c80250d0a008c2a7841111fa4eac308805b0dba1dc4342892d06fe33ba316c7a51ab915c61af83488447009400282228adf196c3278aa88a0b4bb4616422384461054203834f0d0a008c2ff848f86be474a111c34f0d0a4eac308822308cb1b9495340058e3200948fb90bf00be17d438a86850de6008c1fc80050a9e4c342748837208a0e6c4e24005a17e0d3c38a802323ee017c43581a100090a1e8e18687050e23aa19dc67b08ce313a19bd1c30d0e466c47542878d223cca100d2dd0d5d07de2cb874e82a713dc35b413f9bfa379c1684025804a0a1c0a9813f03ee35dc58b802503421ec418487350402133426384cb21e21c5c0d684ef126d08060d08b1700460f9c43b828f0d5504fe01280391a0e1ad435783030d0e02e4296813e82a700940fb83951aee37f41848b1703ce22da09fc0251da205f43948d0703ee35dc6fe8337026e0cec0a982011c3e04fc69280030d0622cc2478b0710a2481219bc309072a4832104c595186d05f60be820883ef00940fb82878a6600e20fbc287004a0e741c081f70d220cec19b44058e5e1fb2143c287004a14b401c415382a62a9a143c02503ee008c0d084050d4e0e9c4f983e70b4a17347c38bc3078227c469f893d067607d45c386eb050d101601281a1067608240a5858f072721646344347903a2a8219dc6490cae298a19bd149041109ae274852884132ac43288c7e840331343288a9283ef07dc0128ed10d5e1a1c01c8bf10cee14b409f41f7804a14ec01c417d8c92195c55a41538ca231d20a5d24f170d04fe8f28c69066d00e62b787d30ade260c5424025804a14dc012834f00720e6c19d843b007209ac012834f07360cec35286af0d0e479433b8381277a10140fb88990b4a1c5487d403983424ef4012834f0e2a008c09f830308ca2fc4135815304120efc3a5874d0a9634ac2f581f7099a169419c85bf02fa00e40a5417d83421c6449e85fb0725054e38a8025069e0684232826b277a2fc409f83030e32008c202817d03ee03841008153077e1b241a3931106861d2c3a686910c720c3428291fb13c212ac42d893d1a8e16941c9450582a61be438c86eb032e351c7b284690b4a173c255875b186a24f43c5446586f647f2202c53b004905f6012834f0d4a34ac1df871502fa4c0c1fc433b80460f9c0708bc3145909ae2988024827f2f0c1de4025827e04dc012413f8a56009409b813f1aee0e54184871503420cc447b891b030714641a6413f8306009409b86870d5e1a9435b8303027e0e6c0d080230b4209ac8fd84aa84d7168437a871500ba141420290450bfe322c1b38344830700949de8bf1024e1bac0d0893d04d607dc37c81830e3e22cc45a885108ca196c32a82eb154e481454c418384d60cec9de81f70df2068406f8bf1004a24f4086818308fa0cb62758599053509ae012833b24e610dc296846104d60cb219dc025067604da1fcc6a5087618f219dc4e90342009419d93bd03ee1be449e8bf1027a04342b892110c5a0fe42ec462d8b96060a2b8c025027a068419d93bd03ee1be449e8bf11a96060a232cbf90fb10cee4558024865b49fc9c18460827f008c0704025827e1a1c01181a10d6e1abc18186a501c200942cf82050bd616fc23a80398d0e11944754025827e1a1c35b830300461abc35280e10342009458b81a70661009601287190a9e04fc34386b70606008c35786a501c20e6c38a843702be4d6401c81e50776))) (q (q (ReplayFast.packedGroup 6 0x3e6a4e0c2411c5611147a48003138206dc7d449c19f7e11147e049bb9c8609b472249b18066107a4d3d3631cd91b3634285f90c2d0306366826f018126862ca8d489303260475649838b3a4642310cec5030a03947bf461f8c3e188431191208c3f436430f90e29303436422490dc92bf0ebc14e8922929f082c35844258832109249cc9cf1382269c49c89bb139124fe84e8f6b0556432a471d1052206111476748ad89561eb215cc2b9057d1bbe37788ac8c8b00f401d8002859b0b34322462d8c5a253a212c425127e238c76e494f9dc2449c224911e87d31b941f445758b2604ac1fa857513f525263479190927f3fd42208ed681871dc4061454ba7be152a49bc5950b122bda2bec5930b122db2254c87f112a27dc9149156826313ac3fe83d90af904be254899101d204bc0988770925b1cbc1f0492b805213bc851491b9eca3ab2479c67d226523ae2f986931109236634489b091ab163438e48cf8e9a1d2c9aa48ab8b2a0f823b9c72b0ee5204633d858a8ffb13ac9528d4a8fdb1cac38e47e58bea1f823e8d17f00511eee2c791328f2b118c32a47918bae253a3bdc4451dc11dce33e8e168a0b1dcc6d944e58b2e14121d0c68709c903161d080c4833f1c640cf46b98732252201cc0390fc903de07b898082f31ae40bc40ef896603ba1a0c0ed0681161e3648586803307a400c47738e1e1ff23aec59b0fa11ab606a86ac8d9317dc36444ed86d21fea215c4ed0f75061e0c3842a8e6f0db49e0470d8e5634522c5c58b0e390b961bf877a84371cac10d41798e6e05e2003c1d1000d03be0e880ee84330b9410c46f78cf21dca356c0d90e19187687e86f6868f1ccc70a83468bf72fc489945e18b1e2b5a2bdc0690e5e1ae4361872b17c21784519456f84c621aa2a5c589186514fe2c991dc89ab18741df4069834201a2249c40d0f9d123e37e86fb1791069e0d3848f0af61b9c954448f834e15f21d2c37f0d12088a1c3c6d3144d0dde22c852881833d5c79f8377208101a603480c100460cde1408318859f1cbc3958a7c85631a1418b840b09263e1c98985f7059d08262c98208850b0e94975414b8dfa0a12060c14b056201a419b80050e32152c1aa80c0866f46bc2e386a70e921dbc45585ea8183008c19b874b01821ab41f385c90f210cde01186b70d5e0c0c1f384d50db2257a125c76711e5052e3ae824b127a052c2c788110fd9092e0348f87004623d20bec67d18a901a6158824b0a7e1d7419b80691182123a034c2b10eba092c0be86850d5e4c642658387000a357434286af2632152c26384cd251e1a44379871906aa09a4922856f0a261d342f48069077d05f63ae817d04960ac429f875d04960cdc38c85fb0e521e52125c2b10a5a1d7412588cf23ca123a327c1a92491123e62c8005179a34042478ab70c9d233e15886871f0e4c64357817d098e233a125c0050eba2f3412591e518d22354328848f152e1a0c527424b800a1d745e682b10d0e3e1c98c86af0606131c348882b119e166c0a5871f049622cc2d4887f03f9138e02b84e291ab1a942478c54919f0c5c205931309451e5649e87949183164c2ca8c3e91570ecc35a48a58b2a163c5484505840a141244cc89915b219e456d48998cfa1a045e5488f80b600da445c67d19011d7615892d50eb921ae389893e8ebb1d74158886b0cae164c2c78b710a7e2e1a435c2b10b26163c52d853f14bd1d7642c875c8f2b00146348d3d0dfa1e54539475d8fda222c6df872f0e561d744358a7c91171bf432b8d3d0e5e1cac3f98bef10d70e643d948118dfa34f4400c72b03351e5600287948fdb001452987958cae2cca3aec7290e56456c3f946a58d0619ec58e42b185622292247c6eb0e3e123c45942bd81f60b52158c1a105620af2330c66115ce19ec57846618cfa1a0c5ff42bd857a1a92320c68f12590b3616689cb1de2113477e462da5423b74225911c857b068415e43f98a620d5215ec2bd05630ac48fb8417217e008c34285f50dea001438984e91aba0fe48f687a51ba648d4677856f11150fbe27485990aee15f44e185cf12310e5e64485c30f2a1b621a3c4ef11150ac615881a1169a1fb485f91f700be17d41a387ed217e47dc02f823d043a0ac403983eb0bea1904400866103362af433e83ee856306843f6839710d6196c3f690bf266200146e482310dd62a743168a6f1536292453b86f9070a01e433e828b060e204440a87271bda155446c858105621d7421182ef0d224cba435c65b10d50e5e85f91f700be17d41a3c6850de636ec1bd8cef268e48d48f091a912460d1c1cb88ce90d706843f690bf23ee1a14435805f06f61cd4379802319de4d1c91a888b232a248c27781e90f5121ae3f685f50e260fe485f800514a621ac400c68519de47841a388eb0b3e2004980486b8fda4cc40cd8a4514d2295446f8a5e8447088c16847ed857a1a9652b865716a51906352843b0c8106360c3818d077d0cee379860f067500962c9858f16dd0016002802500461f4e1d3877f050203823c5c41127c519562e68cbc8c9f1ca43958c828c531a3444743258df62c7a002c0050a660c92302c5c126310e1e34286b7003a103c3c584610a960e1a2b8c5970a090c96002852b0649144e64a85ea8a0b16fc2f5448f8e561f7c9ef867d25c10c960d08005004a1a1435785130a0a) (ReplayFast.packedGroup 6 0xebc1da93af23ae267c03d874f0b0213f437c8a7a816b14c403040af86f60e546bb8b17275e23dc898834280c3002c17f817b0e32153c400800b016a02e40bd8137015e2394379868525ea0c0c30b826501221b742fb802b26c2115c1d98cbb0b2e01820bdc0b9016a200434292f508ca185a0b6c3bf0e96186205cc71910020d3c2a780af016a200430a86d700160ebc36e86f30dc64e74372834d197617dc2fc834f026e0ed41dd88e50d0a0c0c0fb809100c314740ae8060816b1c6405a854f0172316c43d800b10020c0c2348265032e0ecc94140b9816a200438c817a816b02d400581030772316c379868503ee11a413281290eea17a421140b5817246ac62d887b015e002c400830308d2099405a83ad005630ea05ac68507d6239440080690de60efc0fb839d036227c450880b4817346ac62d887b07d602bc0058801069e0ed498b88e5100201a4379868503ee06c44f882651422220405ac069173a337454040af900235dc14e8c5b0d99002e85f800a80ff0c2433583308017002c40080b90d1a0dfc16c807f073a27cc40d83c103ca0f5203fc07f0d1a0dfc16c82e5003e4acc05a407f8d1a1bcc39a89830d1a0dfc16c80af0dae01fc9598ce4817320040b680b9073a27cc28c8d4306860c2c13240b98de62004005816d09ea1ec43fc8685113a233c3a98809078a1d341f7871709d2485405c831500d2198419286630ace22dc30a86cd0dca0994214893f0a3a120c47148b78c7610d450343ef8e2e13a43ff882f07dd1ec6298800a8f0f1bcc30986dd0e9d05b6400834f00161bcc34284f50ff222743d88731073a1c444f988b70e9a1e1c4f8880100d21bcc274939d0a320d34372861502da10242ff8925148122de4f98711073a1cc4379834f09d24e7445b851926ae18523d8c6850ff21bcc400834f113a01a45f8812d166a44ca330c66112650c963d886f906491e1e3a684eb0f0e0bd428c851700620c3453b48b7a62e141c3a98422913b0dec1ca8b1707820a3c404d18f13cd1fe6295800a8f632fc449b84fd825a1c7227ac685215e4b9a236c3950545002e38c8801001611b42a792f5254e1b9461d446d8e32002c400817b869e153a057cd77053207cc1bd83cf072a0c24379826512fe012c1a684f5015e05ec97f400b8d0a002c40086f30c2e1b942fc84fd08da0dfc956446d8de6200400586170dca1b5c36e86e30f6210a40ae800b0c2e1b7436b86f30dc6200437287b10852055c236406180c200dc4e089388f631ec400586f31002185c37284fd069e04dc23686d7113a48242e2812288db1ec400586f31002185c37284fd110204dc30b85f70bf201a405c92b30122018401b896312224b1423647b18de6202440044fd86f60e540fb83bd06f628b445b400b8d0a316c1f5880100d21bcc4408809133e4acc2348ce50c6e13f413287b1031e002c5088a5089fb200444086f30d0a20244cf8c5b07d601a427e8a110a6e4c5c5ce86fb0e3622cc42892a304ca419a27ec80111021a1405c86f31012267c43d871707d601a41a793170ea613f419583090ff228445ce86fb0e3622cc4288a810bd2330227ec99f0dd2137c50888c1173a1bec38d88b310a213f45bc4a8181824a8a508c6f9246222cc4288a1090131c5c0fb85970b720dec404419782ae065a45bc309072a2c5c89888b691bb237452c4a7f860e0d9253ec67b226529e63958a8090df0a0467287ce900342fc97a8267100204b40cd82ff0c6e19ec661818f14b120760349132900301a440e88e110012076249881d14f21c6431b847f05fe3d949c283f920cd207629588a514f201a43798a5f14ae294c52c87210dfa134c45d8b0910ae169494981f508fe0a9c97f8a5d00322074534886f09d21c3c51a4a7980d214ac59a812d10031bac39088b310021f7a538c8010e39253e102894e919f4c5c0488a0501fe233c1e248e787321c3c4738830926701cc49991328097012c8294a4b94e22a8c5528a4b00f229e2516cdfd243d02e605c928f1459284603b8a1115ea064c57b867b161929ee62c913294ef09941a64a738cfe1a045234a4d949a1a0c5494a6f8f122b524e6c2cd08c2005a114c22904c913d63b884f4922b273448a4a6b8efa1d343a587c10955293e034872094931c44821834c94832444899496592ca40a251ac7311bd128ce11989c6856719342f8935f056528be83e902502d23a92516c8e50d65289e06f81aa94232bd4341867d0326310a507c4ef22c5280600f80b2828724ec0a149ab8dda26aa4fecf491f42000a4fdcff71f8d152e0f1876c83d348240f481eb0ed914fe72e8fb91d12059c80a44a18956015405984a101aa456203bc6eb0e3a1c6c29f85930a9622ca01fc03f00ed27de46b8fcc93d72ea44f548cba51214b446546bb8d76271a4f5cc530d062c6a4d3cc2f1802119c60c42f985f2059c2b348339066269c72a49e78d561aca4f1c7a50d6d022e029808a87d31b9c1f444fb8fba355c705882709f51eb60108035014613d43d649cf8e52486a4ded3d905a124ee4de89cf18c124464888cf31275273e1f883f518a126f61f983f5187925164a2828b1379272e2bc857f0e9244dc64341f78e6607da4e4c5890b1e31024e3c6ed22e127165e6871a9387453460348ad8e7e1ccc39e807b208a22b2060c0c11c5520ce419816b02d2)) (q (ReplayFast.packedGroup 6 0x8cc56144938dda0fd424944f58006235c1578fe489e348fc50944e583462e0a26ac30d262910ae086842a88db0b5416c821f08d912a61fa8b5c894b0f5416a449389f61b0436189310c1511a62ca89c88873164c50e43e988720fa21f0d18b03350f461418630879f17448df43ad8daa42ca1cbc03521810d7e11f80c485371a04519419f8346178a065c069075a0a6c347819f0b421bd48c98397033619e439580cb07c10a6e1cb819f0dea066c33c872b01960f8414d837b11ce17f214dc397033619e4395829b0dfa0d7a14dc19b0cf20e5c0cf83ad079e168433c872b0e3a1c6c88690d111660fac275889507a233f4231829a879f1cac4ce83cf15890f865c78ff913390e5e295819f83361cac33c8397033e0d5c0cd86790e56032c23483e116f204d42be871c89070dec1cc90fd0e6a08943658f6f04961daa1f0c19b033e0d5c23485930cf21fb20cfc19f033619e43958397804a0f841afc7bb1661067e1af86fd033e066c1d6848311721c6a1afc0cb075a25341cb8b3a833f066c0cf86790e5600941f0835e833f0eb4087819f072f1dfc1cb419f8336032c3008b790a6e28ac2998575033d0d7e55c8b2716621a0439787ba819748c40cd80cb06fe0eb4347835f1171120e1bf868f06bd032e1d680cb09aa12a43008493094a120c42c92c489ab032c1d684d509533de4254923111661ca437680250fbd135691888b311621ca43768493094a12a47ad87df0bc2158c2c78b048953180442c44a5a46222cc40687290dda1a0470b819b00f22cc2249d23111661ca4376849315c62b8433c8e16892748c445987290dda1a0470b8b4281970eb4343859f1326129434883a10d66124c41580cb246222cc40686ed0c0212a426a8a3b0346220c44c44d583362b0c03c8b2e819700a46dd80cb22fe1b4c01a895e895348c4459880d0df21d4439484a90b123524962867915c512a656f8be9230a292a065c02906f6032c26284d4894b0eb42cf8687246222cc254819a892713944c9859f0d0e0e84359882b08ee0f9a241c5890b1e2c2a232c03303590eb6232848308ca2cac37e80c504620eb438d44838cae29621d6c8b310fe0eb2232c06908c911a637e8ff924e22c9a232c5950cfe03141188178886b2cd438e43ef8a062d8a1d2c72f138d0c9632685b48263166409842cf8b321ff2092c42b02490a3e2c885e4844f4bdc51840838b32020a104c0f512ed065e17f83a482f70a3c58b40c580d20684104802b07de05ec0cb93bd127a031419288a5059e089c5314325927a4ef459a8fe708d20c921e7c28b16850c961138ac8818b4ef44f98ed10e220dec1e78d77162e03140f986b10e6e3c140d687450ca9065e104888102f70824015817b086a2cd4192819714aa24b4529432582f6082459a83ef086a0c942328469846605e2232cab90dfa1c740bc872f04662aea1f7c20900560fbc23293bd188e24f453886fb172111961f78209086a00ac6238ac716c62ccc5a28683125910d638c828587323a5c1bd870f0efe0c64142830f07ce0d5410383c087df0824440817b841249d4295802b0e3214dc2998355083205ea104c1a104110f168f783c0877f4c2c9d6435f85fe4c2c31343438d221e120bcc1790d761c72104c02b068608241af800514d2243c0bc8b6b13d61bac2ca9183075b40a40cd435f868608241af83ad000a11921d6c52b07590d7e55f867f000a0d7a1d6c34304122384002923111661ca46a48abf158219fc7ad420980562e5c1a1802b077e001491888b30e521bac104893d0a560eb21dfc00515f624f41ac434380d20d0c01586eb078a065c534872924620efc45943c580560d0c1e286eb086a243c0bc8acf171e0fbc45984a516d510d60158343086a0f14232d23111661ca459a8d48886b2afc0158343078a0c9437c872911aa2b121e2cb9716c61be439483c50d0623545c343c5961e163456c8729127a0f821a1c3c500560d0c53443c5878a10d4487802b08ca2dac0bc89a111660fba232c90f02f227ac56e88ab160510d61e2802b172d0fbe7fc871a878b14ac01583c5158e0c9447092c4878b48c44598729041223846a4420984124b143418b62877f237452f43ad988e1f7a1a1c197246222cc3948343148a268452c435fa58a165455f434392de4b12198c7d711410c96340867f157d0b966c58da704de33120cbca731499060e9f284f082f704dc01c90b71fe2446c70f89f904660baa0b6c0eb135902e636e8616816b14040c980f28057002c249816d005635741d78801072a01a4342886f05fe44ec05a407f8dc61b74417402b8016124c05c91e510021bcc0b6802b0bea3d749dd867700fe15ec40e402b900200ac4f9871118764bd43728265030500ae0b680b923ca200403486f30d0a30ec43792f500561b9431b817b12be22720b6c53b001500ae61d92f504ca00aa05ac1371cbe02d205cc533001502d64fc8ff0815f105c20480c280c3475c982400ba17e002c17f8061001620043798685015e1cc41ce87cf18760d7c0158507191502be05a800b060602443428061100201a437980b9015e05ec2c0814708ae32540b6417b825a17ea0b6c069016a002c40080610d0a02e4057830301222394379816d077e105c20487410e9a10d40bd863b1196030c016891504ca03020bdc3270ffe218205cc6850de6) (ReplayFast.packedGroup 6 0x4374226820900324374259844d01ee3ab408090cd05be0b6c86a90cb0c6a211c422928d0f3604649b590da8233437408c8045213a087c151836d0ea90466242848d12aa0f6486b40f783a24374259844d01c60354077884710d2135c2428489091a436c86b83911f4503be03a81f5089a437494692b90f6e058c1f2816b1fb6044c292838321ad00668718019219a040c841806b089a437407b88a1108e210c08c88650d3a03ba08cc44d251a398207bd083012a437422682088033025403590dd0966113407180d501a6365c6cd82ef05c203dc1048847108a210c84192b90f36042c01388cd01fe00fc0ed90d520ae3ab43d3902700761edc86d811b0e6e058c242848d02c2435c19f90d32302218a003c00121b2437c00390df21b60f3407d908303a203f4866806b21ba12cc22680e30032432c3cc88f08033436c07e80f921ba00649a4803f9d5a419c01f909c80330f3486e84b3089a3e4a003c0fd219a4374259844d01c6001c3c68797247a206400c84d701ee0f1c242895521c5001e86e84b3089a038c00384dc8033113486e84b3084d001e07d908300d64374259844d108e210c94680191d1a001a00cc0fd219a03e475690dd01aa365c16f82e121aa438c00c847d1eb20f1c3d6888d0ec635fa00cc0fd219a0b6c86580f91d5a056486e4001a1ba437c25980010032436c1ef81191ed603e407e8ead219a0b8416d863521c6432c4238955257205660588499057e435c83381588233437c86e84b302321e7c40c86348233437c000801921b60f7c067827d1d5a040407f90cd21060b8416d90e32196255424291a1008a06f42cd909d1fb6046410f888e84fb006486d90dd09661484866810304f914861ef844d05c218d4871884712aa4ae424287ab05e2222213ec01921b6031c86e84b3089a038c13e878d0f2e219440c852084fb01d4226827c80334374259844d0f76211c42292b918361e6c00c90cd01fa040c0808f6b1d5a09f63d887b68033113486e8d971b360b7c17082db21aa438c865827d1ed61224022909d043e006486b805f0f863ab407f862f0d86420a00cc9010aa2156c00c90568c5f035406783d708b600dc21e918d0c5e49ea3e1c7c30f5509f686590dd01f23ab4870827d269242723ddc44d21ba038c26b84891ed603f473790cc8003437486f84b300ce3dac07c80fb0c6a3ab484190dd089a038c00087b18a3a0f92000c065108e210c95c80070002020231ac44d21ba038c26e4067a1ba437c259844d01c6025428e902700ce076c31a47a79d5a00ec03290cd012a4374259844d01c612240b684d7153e0a94154884320ce432c46680271b92415c1b690d48c6b042c08888430aa2135c24284890f75113621f90dd01aa365c6cd87a721c2114c2268ead21ae040407c80ff07ae14548668f6b210610f428e851121be17740e8902700ce1f5c16f82e105b6435487190cb0c6a0da43d847d7a1ba12cc04a80e31fde044424284890aa21eee8af90da8f630b6c3fd90ca8f4f437486c87a1888e43823c2d0d708a243823bac2bf21951d6628c83e48eab06dc82b4737815a0aa46ea90ca8def146481346c3837a3f6a360d0831d5a0f940b589b91fb51aee4ff826288db3434685874e877b11b41de469b8eb2431233bc733248108461088b4c83f71b7434686c92776184420581fb0ccf4c4c6ae41fb8e8219dc33381fb05a919de399913900f626d499b81468c6f138437b456783f2159a0f7d0390ff6206c4f982a3242a0d340f7821f25fe0f5431b466b8de6185c39e86e888f7387c065884a872f131c7ac847b20120e5a334c57320e9036e2cd80db1bbd13d60fc8c9885f30be427a89f68c57007c9cd4291847e362c124ca6727462b320d7c88b1635022601080350cd6022413189b5004200cc01a84630c561e9c3aa84430b650226010866b028e00843358735006a098c34d8089049219da044c0210cd600d435d82630d361ccc36e86d525a20ebc1488775011219a439391a10f4e0d6c321862305fe06bc1458aee849309243d046bb804219ac2d94677974a29d41288bd68cd71cc439a8f65011a03548f788ac8cc714543504661870a070215bc385056d195e034907284771bb45a94239847608e401b464599de06aa2dfc6450101122e34286af1eb2131c8048fa3091614cc4db448b8d0a1abc2638d5d014616fc081848b118e352a2dfcd5d0d0a028c3578597098e17ac2df83e68627088418946558dd2460409088628c7703b40434223a5fe0dfc111446181f6478a1b3d1b108c10cae9ce836706560e1a318c5390122023c069801d02c113f627e8a568c4f3fb43574615a4f636c2305c4af090e228a1d4c441075112f692c923d097a25e41c44575803a26c229fc53f106605d4497827f04ea059472c44499f8a3a3c0b3901c848338ac2ba8449048113fe032806b1db1043608681330bfe13fa2fdc02b0bcb10449d545e3932200aa2f0c59d0bd516d686c84bd21bd161e4a28a028afb0af42b6457b93fa0904220857593ae413c4eb8e0f1f5d0af613284d484470af4111425b8e66166c12d45679aa6471484844d58e2e13522b1c0b3003a015c2c34433861a43a2030c6850de63254399806085631a142058317247610cc158450399de4c6a20ac5f30e1904be097802a880f101c20a85fe89fb08cc55e44fb94ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c82b90cb09460d6c4d4400780223ab48668f6b008e12343ce8889008a0a940034047a19a0cfc75640119ed601d4028909d21c2180c008804708ba4362008c1630021011e246804707920ff40ac882280eb058c03a406d896a12cc871866f21bd003e0b18001001e3ab4036902702ca23247ed407580024912036d0e102c6003c75690dd0a3a1df428c90d921ae437c221865d0a4900663e08f6a80230004048400f83ea01d41f2851d00ea07d40b58fdb07ca044c0b1800f20ae04cc02a81b71ed5003e03a81f50eb216d400790df03a205ac7ed83e5022603b403281630002027c0f392c9069600447b5809503f244c40d58dd50aa2234486581110b620b9c3fa90e31092131c86e898121b6122426b4011813e04f400888d1197e0972007c07503ea0f940078f6b00320c240db8cbb20ad016e9468be68033003c7b5807503ea0f940b192c90ea9003e03a81f502d63f6c02a83e50226058c0994001819e034c00086db0032420c02d8f6b01f23ab4007816302d61b047ed80550219003e02d8f6b01f23ab407e90cd001e437c00c908321ba113407190cb00da0b04833863b058a1e5a071c06501320b6c104406d80b63dac07c8ead00ca03f4866800f21be006484181d121ba177425980010dca1b6c37380e31b2e08ac150822706d2415c86a80972465016e0778fdb0032420c02d80d3036e01b2077c01900cf06f4841401981aa034c1ea81031ed643340338fdb00320494056c1bb20ad006600c879d01a603541ea8f6b01fe3ab401d805b21ba038c65689e9015a435c86d84851f4500660338fdb01a603541ea8f6b01fe3ab400790df089a4a3495c87b702ce409c28e90d900324dac08c406781fe040c02d800f21be045482b81d712a6000406980d507aa3dac04a80ff1d5a00ec08190cd21ba003c86f84b3089a188416f82db0352435202dc00f00021b9c86e806720ae15e43a4874d0b3603bc7b581b70376420c7ed80ff0206433409d805b00ba419c84e82d921ae0abc2468a4682770004033905701de3dac0dd8fdb022e003c6a5813a81df003c00080671a96415c07d9083036a3f6c08b89dc80cf437400790df09660004069812106d606ac86a836f0612077486580671ed603e407e80fb1d5a433484187c50bba1f5421881630d81019e000836b21aa048406981ab06de0ba4865800f21be077486e84b301c6050486681030202420c75685dd00ca019c74980ef21b10506000812101a606ac1b790cb01320dac86a82e9001e437c0ee90dd01c60bbc15481851d5a03fc84185dd028206f40ff8fdb02c6013c5d54185a1ba003c86f84b300021b9436d86e7089a038c6cb8d9b00ea019401d8ec510e2156483390db091a195486b41198232436a0a0c00f21be43742268330824b000437286db0dce365c15282a90281003e86e800f21ae06140928ead269e1e3491e852502d906160c2812582da003c86b80f9024a3daa0c2c519001e435c86e851521b2035406983e507aa3dac24683a8801f437400784b102db145486c4141844e432a007c00121ba050428a851921b2409c0c2800f1d5a3e748c3816c801f061486c8001089a038c08080ff219a420c0e6800f05b606a627690ca830b058c3be816300023ab40b38fdb022e0e0a0b6c9b306d6415a0a0d0d5019e03540b690830abe433416f81411ed603fc756803b00ca0254000844d01c6145428c90d9204e07640078321030a059c9a690671fb64dac110811710c6436a0b6c1f502da3ab408083c282db046c86e4141a1ba03e407d8ead2106046e28a816d21b103de25790da80db004482b4001800203dc86c827d1ed6046c03690d7024b040435a806b21ba12c4246814121aa113407181251c6a176c0cec39109ad050607f90830202433404a844d21ba038c16f81cf0339049686e848d089a154409290570ae623bc86d412581fe06dc841406d823603fc841827d1ed64374000805308be01b4242848921b60f64334841b20ae142c0da8fda80db046c08090cd04fa3dac86e80f721b212c422680e300da42744df804480db046c000844d01aa034c0678d971b36117c02985170a32143c94f83dd069201b4374860f002e2f8c20e81410a56049429785d90352085a08dc27d1ed6437407b90d90962000406a80cf1d5a0b84841855f219a0bc408d43a9a1ba038c1d48391908e4a34292433fa5721f0a178c485000209f47b590dd0912436c246937d21ad0b86756816d21b909f686e800101ee436407c8ead01f6420c0b6c5190682409a0acd23d0a4903de28a8001a1ba035406990df096600042ee908301fe0f540818ead1ed6433407b811b889a43740718dad0f8503de000801921b2034c06a90dd21be177484183d51ed6121424491b121b5006606980d521ba437c2ee908307aa3dac08d90db01ee034c06a90dd0bba420c1ea8f6b0206433400c80d301aa43742ee908307aa3dac07f8ead0966113407189bf1111046e86e85dd2106040c86680d301aa0f547b580ff1d5a113400c855d13d1006615282af000f0aa43ba909c8003437486f84b3089a000486c80071ed6006484180ff02063ab4866803b0232436c24487a702da0bc454f411981fe3ab401d8103219a4374259844d01c603dc26b8a9f108a419c3cd8889054a0aa43ba40f7a1ba0354242848d1b06435a00cc09500d6) (q (ReplayFast.packedGroup 6 0x12242438f6b0aa6435a007c00100b63dac00890d7001e1214672400f807e409c00c851d001e016c7b590d9008a26040c0900e808b004c86d83cd251a2a2c86e4019803243742ee80f50026436c4239174807f00347ed801921ba177407a801321b612e426d89e5108d0046007805b1ed6006486e85dd0026436c00380411235003e00c90dd0bba004c86d8007001e436400890d7008211747564011801e436402d8f6b003243742ee800100223392007c43f00b63dac00c90dd0bba03d400990db00020f3401f90d715164a34007403f8026436c1e6801921ba177407a84b9090e135c423928d1515003e423800f19c9006686f8515007e006402d89811eca3daa00cd0df0a2a436400990db001a00647ed403f8a2a436400990db001a3f6c21f80198a324dac02c902680270064841801300b63daa009c04521ba0064841801321be177425980f5090a00fc1e9401382da0064841804521ba121400990d700da415c04b81cb00de019c03280a3000203840f890d505d20b7c86682bb14020a72037c441096201ac92d406d80ce0194051800103d60382033c04521ba004c86b84410962006484180f5090a437c2ee819c80cb011486e801321ae11042588019210603d4242800d1fb6001c262847721be177426b81b51086415c25e9131204d01668c488fe808b437400990d7000e330c756934f007e1e3200cd0dd0026435c003803f0f1a4d3c7568191003100fe00990d7247a4964292805921b1006600c801321ae00347ed803f0322011486c90dd01d6123429284b1088206ec9469057108e0a5c05f4045807e010e0008044807f029400990d7000e3ab4072803f0a2a437c02191870f264ac4870403f9d5a004c86b800d1fb6001c86c89990b7e1e3491e925917ce03242da87e90ded004e01f80131ed50176521808080b3145486f8043801a3f6c003851d00b100fe00093d480270f6405180070002010c21f845908be436475690dd21c203c43db84b1007e1e34423923d084e10b4009861f00da131c813805b06ba420a021c05d21ba010c75680670a621df2021c00d1fb602b41ec90d900ca03ac003800d1fb6010c0408797103212c43c6923d084e004c036902703ce028c000806f098e0382037d0d90962001c0068fdb008603ac040878d247a10b430f90e080db001c7ce9187096226cc1c4905721be37e433440679ab63dac0068fdb0f46019a032c00d1fb6260426887a300ce3daa02ec05d2362130c24c8f6b001a3f6c00088c700cd017628a83d90986378202dc00d0d8501669b79026808f35743d28c3a808b11740c8809080834d3c711860a8023001c21f845b1d5a4384078800f108e4ae4043801124f10036006853700b5003e242849901ee135a006c00f0a76003201fcead000e4ae43db80871ed6254c008d31312b100360068136801f003c0069116801f003c86b800d0a9e45b40c590831d5a0044006854f03163ab4007878480230104076800701021e5c40c90dd0236228486f400f801e00344f0400f8226409c0068575001e4364008854f22da062c8418ead06824372008c0070002365c6cd853d0e124cd493d8ead0c1e43844ac844b1419003e02e800d1b2e366c46983d708361214007905713c200c408381170226409c00885f521fd00460e983d7000e358c21e8c8514da436c25690df1366156c3d792431836069423883570546263a007c00d00ba40aa006c52d21ba0034298800e801b14c486e850b21ae003427c8007000228dc99a8ead00824d3c3c6878f24b21fac03783fb07fe43640098601002e145451c851d21be16b495a9026801b0004220844f21b20034756400f8a16435c003848d1ed6403c756844f1431001e86e8163000e003c3e08eac801f0044007908302c6000401f85e9041900fe0088007001e420c0b18d9b03c607848138167019a328c7ed4011802243642588007001e420c6cb8d9b008e176c02a8045130202f402c8045017a031c6cd8d97000e015400890d9054a464416582c9219a419c179803e80b714ac09b4045808e176c00890d90962001c00790831b2e366c02a8ead130203c4022805985a63dc4242805909ae435c02d8846808b366c6cb800700aa3ab4078801121b212c403582cb2322427416182c900890156661894925ad011e00381630f82003c841800102c608340f0902703c6001c75681671fb602149724045a19a419c9c590ca8023001c0b187c1000e003c84181631b2e366c7568011008a3f6c12f92e50d1e011c24d9190808f4b9402a825f045e1002022c0451d590046003800f2106365c6cd80111fb601160b380278a3a409a008c25f25ca127424f9190800f009c0089027000e435c75681671fb6142c4e84027800e435c0b1800102fd00467b5800f210607840b1801113723f6c96480ac80233dac0088fdb09aa003c8418c77195e02b2008c00721ae0174007919f2105001e0b18001000e10fc22780911d59001e7b5848d07d6003c8418011000e009c1d98044804f003c84183b321aa01b47568065091a03ac26c88431032011c10283b900da03ac04a8d971b360f9c03a90e305da042c01381d903aa437c81390570b7644c203ac5e91949011e007908302c60ee46cb83b321aa3ab403280951b364a749e281c920ae0c840dd82ed1fb6438c0c38ca4808b435404f80a10146) (ReplayFast.packedGroup 6 0x17a42f380670de6144c9899253076601ec263904480cf357434283b90bd21e1a032c5970b7217aa031c0310c9d00262cd804900121a1c1f6823e80bb1bcc8b44051a742294a026c913172d0126343859b009a0124014847908aa01446dd405b849235e202cc4f11445015e34384a71056015607e92b280a31d1c3699194809b01240268573005101360048049053a08b411580291cb6013434387330d5e1d9c3b083730e8e1ba2026c00900921a1c23c8029053a08b447b84770d6e4c6449a822d0456007c2cd87330b9e150c07e87e104c2494a024c68700c600242cd86871bde20aa004c6870b360df44958049034e0bfc02682d905a202c400486b2809b0124343859b06fa1ccc3a78423125601341608062809b0bfc369837d11b21a1c16a89af016212ec359404992560df4343859b0e6615cc23b804d0e9e0df436982ff255246542a180b10091013649584770ae6028c1be868706224aa48ca854309ee02c416c859b0e66108c75b404986fa1a1c16a82d924a60a6443140458cb218da021c12b1659006601e8a2b0cf200643488693144a010c51480690df24b148868dc507d628742c785891442287c7c3807101060b1c64640438e9a1d1c3a086870e0e1c94645932e8033010c0348a29003228840228048803300642a48a18808b01a4514874d0cf21cac376858f0fb2219c42984630a7214bc50c8a1d0fe2137c35e84e1139e4dd450f4043808a163c0218a20808b01145148679258a012601e8a2a808b01141f0837f09e1011621c858f0a822882021c52b087101062d0859b0b3e287450f8637144100f601e8f86807f1a1c359403d91d223d201dc19b230a2822019c0332662288a019c6a31a0e284c50e82a5141213c429c89ef1432287c1fa86590c19006632c8a08802b277c7ae86a100be2f12009c2ff0d120dfc1ce881b13e61c4497f81e503de1292008c70b0d0a1bcc2fa90bf0d42249c28d400f8cfa0a2c18382b6800f14e4009800514ce004c00780010a7221ac0028b9b0c460044003871704ee3b6419a8170802700cc0078001062a001c21f8ee1003200547c0801321ed00ce0038147001e003400884d50e2e1bcc02b87710c5247842ff92970691005600c80071dc2003c435800d0022000418a8601087e087c9a4857d1f02446c01d87ab05720f2c3c6878f220e448c92387eb05ba095c00a83fd090a0d9a00cc01902be055c007800712a6003400884d5066a0d2c29683b31b624c4c013c97d211d006600780110e2e0cd41a440138d321eaa008c0a30046448c04e8f810126449c244895c801f0034003843f043a003c30d84370ade0c5427f8011013e028404e80a300463e0477090f72246447c83580e5272a12dc416928d230e22bc817833d222a075474940118de6003c2fa800d043a15bc0038147251215b48fb400f9bce00360038c3b217e003c006822912b100360078c3b0bf242fc003800d04ca063a006c011001a003c29c8317005642fc5cd8c3b0dba1b8c00386f3273a004c06c8a030d561a4c1014013a17e30ec37186dd0de64e7400987cf081e1b5c372877102ba4cea009c00f187617e485f80070a72099c4ac853b06a9004618b802b0a722e8c006c00f187617e43e784030d0a42fc18b802b000e14e43bf847d04ca063c00683a707ce028404e80231406276c7d389ed01ce0b5c23385872201003661d86e50502003418c400f8a720c5c0158a66800f001c22f87ce800f0144054800700a21dc422f9008801b224448e4007834233ba000d0dd0022009c00380131d5a4384229800d1fb600f407880810f1a4964008800f210600043f489b303b6415c86f84c9118d004e008800f0086420a008c01121b2003c841801321b600347ed800721ba00648b98ead130200f4078805c8033437486c801321b6365c6cd85db003200cc7b580eb09121e848b240339986015424e89d28033437400990db21b212dc7568981001e420c00990db001a3f6c003803d01e2010404090d70f2e206426b84850912154c7b5401180320044813801321b64364022936b007e1ebc60d87bf0aa200cc86f855b20ae003c84181df087e06b400e8d9c8067436400990db079a12dc8138011008a10bc01f87af18361efc2a8861b0032003c841800103ca01240048059009a415c0d688bf003a00cc1bd861c809b003c841800d1fb606ec7b5804d03423dc202cc4cd1f49012686c801321b60f3425b902700220114217803f0f5e306c23785f30f7e1ed40a7936b087e00640068fdb021201ac04d80011b2a3664871898f0d2e189432f8693053e42740248777042a016411b905680b301ac00990db013600347ed8109079a01243bb820f001e420c0f28c1b0f7e154402c90d503b20e3c1ab920880b30db4151403f8026436c86c9027002201149b5843f079a12dc00c800d1fb60424035800f2106026c00380010fd205241c489b327a6072418a90df20ae435414f909d009200fc237883b0ef2084c865856119ee0db42e89208807f000404f84bb0026365c01f4045801a3f6c084801321b60f3425b80070002365c414882d1836461c2378149071226cc9e9831521be415c86a809f097600fe4c7825919ee0db43b28a348033409c86c801321b600347ed80071d5a00f44c0936b105a4d348c38797147a1fa2008d0dd090a004c86d800f2106))) (q (ReplayFast.packedGroup 6 0x2e1c340819b010a1cac32486fb1a5a1c741188b3500924342041c0a900d2066c04180a517121bec56280b1012641c2058c6f301061c640bd82848127225440685f30cfa1cac37d86eb1686024c505828b06ca229c33a81990346137c2318ce916f502a6562819b0cfa1cac03480a517121bec21a4083971e1ca4562819b010619f40569012814b02945c380cb277a029452f8ac5170e2e3c37c91850335029699880a523ed021604180690dd62b140cd8b430cfa1cac5c380cb0e2202a439d87dd0e3a205441c86bf010902a601290d101062e1c0cd85f1158a2d0c145867d0b3202a444b87950ce902a603488b50e41020e0348ac503362d0c1458b8f01521be401290d101622e1c041871b065a493445940b1958a02a401290d1166a2e3c034819b0cfa029447e832d08c648c44598895051247dc5c440ad966a002486840a5958a2e3c0cd80690cfa02942088025258902a60cd867d18d22e3a052cac5033619f45c78729166a404a049cb4300262b1476886910df600140cd828b0be63b4c33840878de63b52042c88711da4b8a040c395009501de8079317095501c6442922d0381019e03e8e5480a73a1c029931d0416169a029c0df0b7a04d42cb84f3099d01162f889aa807b03a4015403b80121f42019c041007a00660208019144600ec0198a288033006402280412662289451486fb0016288450d858d14f2066a022c019145201049988a250ca2282200cc00b0a5e0062020c0450082014c511800b00e2015602980551445014e01d8a29003200ec29a8a2880830114515804100a601560058018808301145158055143201040cd40459456015451580450a5e28a2022c719033628a450c803b1446002c51086eb00d248c445988bb0ee6215c509804500e2286a022c3790b520112020ca290076288c0058a1d14421ca40388076803328740cd872b1442019c5158539003228640208077943619ec1474067943a066c510803d143600cc5118077143e124403340778e0a23a48f3868504a61a9c35885d30e05006629c819b00ee288c00c805280ef14e450c868523ee402430c85f70c4e093c16640418082288c50e803d145628841f58081143e16a40c9884f228e479c348875b0e0201da040ca1d0082288c01e8a2b14421ccc004859b0846285c1bf8a1311be01de3858a1480e328840cd8041144601c401e8a2b00aa153a038c03d1456066c208852f23ee28a451286eb0df201a438f86931166240c3b985a9142601161538a1e808300f45158055007628a42978019807628a450c8019144228745048659008a010433b8a1e80ab01542968a1c80ab14e4514803b1446002c51086f90e520ac450d80551022066a02ac0691451014e511803b145201dc511803b1452286c29a8a230e5219fc5108053051e2862029c05300771c640658055144a066c2f88679277a28ac01d865705fe08c47c380c4806700cc033c539143100ce3008a090cb200f40198a1a80cb167c2db405594521bec0cd85f10cf2032c034915519a608c4459889500aa28ac76886910ce20a0c6bb8a17110e11fc50940559452334c4598895033617c433c80690df64554118803b0d26181c338403b94521be401d8a1280a714e4514403394461214029837b006628a406580c50c8e3b4411882830d2225940cd403380a62824511870b142a01941cc91bd0d221c2c50a867f143a0fdc02a803280a7288c033807100b2014c03bc52f143901c603880671446121450c83f300ee287420c8053047e42f203bc52f00cd014e382867f09f2014c019c033144901c629c80679446121451480cb018a004c11f406580ca0fcc2a28a1880cb0e648de86910cfe01543518a2480ab0c946b48eee80a717bc33f837f0b220fdc0ca887d104e207c0298a1707321dac3488055142a0c9450440558c8e0f440cd40538e5e340a005c00b00ce0192005c53500a614cc02a868500e201dc4d3800b23ee184416685f70c4d002e02a807100ce002c03b85370bd61674425858107d6066c5b48c7108ce19ec6ab8c5e80ef015434286af010214dc033800b00e217ac2ce884b026e14cc029807716b1020634292bf02520e5a03bd0052006114c727407183421a1403891af00ce014c02a802b221601dc03886b9191101de181810480e301c40408bcd00aa002c042899f00d201da042c0670bc1020629586850bea01d48fb8055005614cc8ef40718a660154015808100e247da040c53300aa00ac15f8d7700a614dc03385030a561a141ed802b221601a42d986f319de478449381b10c4e1c5c374860f138208447d84077825a01da03ad2df0c25014e299800b00aa019c34289e30c261f3c2fb80530bc2106a037c67d18d1012e184804a8017170c005868500de18148fb90bf00aa14cc038c52b244501be2e085c50d0a054a005c0550a6a14cc06780a1032e006c016823d0016261a036c5f523ee017c11e821d0c7d01ae2e385c907cd015e0cd869317450156033859f2682019c2b4859f0d0a1bcc03590bf00aa07dc3a783ad0dbe1b7437081fb0cd6051402b405580ce15a403590bf0b3e0dfc02b868500da015426280b300420194980406d80ce15a4342806508e901ae03385691326167c3428667094e11d4262857107ce3e1a033c0670d0a1adc2f485e70de60ecc289848b00f5019e34286af0d6e) (q (ReplayFast.packedGroup 6 0x56429782ad0e46216c379808507b6051c64540159aba005403dc3af05590056156870b03421a1431c816d10b6357418186f30e460eec00a80bf02b21a8406d817701be479c1668d7100f6322c24e813704824b243d4852882ef1a140d0816d0e1605c631c81590d4203f498c41598d0a189c21d85112556017200ac685034205b438581590c4e14bc00a41599aba1bcc342870b10b602146458723001614bc1ed81478a524b240ac4085828e0ebc042416d8042478498686c9260d05662d189cb229615fa0a9c0cd1389052e59c825114cd01260cd8ac90cfa01240cd872b00d21c74809814b02222e72024c00b0b1e01220a8c72d18d5053e087814d84a60c620a4c75f018502661bd88310bfa0e6468885d7035a47a404c414596b60e1459e414196a605740658151042214bc5ac401180223692085c011021504fe14380c4827b446c3bd911e82370dec4938370821b0bdc1f984a881df091c6ac40b58a7a1d4429a804b01de0684300852f16da00941fa80b510aa209c0fe40ef8ea21ecc44981a1075e3e1c0258b850a5e2db41fa84fb0c0208fc21f8419236e42f485d865901dd012e5c2804b01fe005c29c8b8281ff068407ec0fd066e043408740fd8d0a46bc14086b91d2e0c62025c969066e03f45be80cb0e220e749de80ff06fe0bfc009804b0d1204fa07fc129158503f60058533002d03c60a680c4816703c407f8f650166281401340b381e203fc059908e81e3023402780911eca3fc40c8898c81a3212c002847a81673d940c5897c8137478467780f0813348240d6801d023502565b480ab159901567b880b319da03f41e0403b8cfa0e32008c03b149e004201dc03b116622544b98d51033500ee02a81a1002200ec04c8095057e00aa04ac6f30d0a36ec008803b013201a404d80951f121a1424e8c6c81330044034809b0132440201dc2350075025e15f8d7680ab25444598055001622cc40680670f92025c04a80990b1e070c1b2836303f20c141c08d390065015640680970132252c53f89508023004429a8984802300444c2853d12ce0154694812b006500460688985002204ee29e80328023004404b809500aa13e4012889b20b6166c033853903f204ac0df87cb10a64ddc4ab83f112b5015629789608023019c4a880110b1e026c04c916f03350046008898b0e1614f404b80951296006459a888303f2204c3e681c280231c2c399859b04b6490429e82ad076a0edc0088a6b04d202fc09b87ff00aa14fc48441358cfa066a068c067130a14f42c78097012a026401981f903861f1c40580d112a20d941838323129503461cc80d08253032c3408135046600141188129018a44cc396872f14ba002452a41358196001434081790253163c033412593f61122091c37f10620e642eb85d521fa13dc3c882072131046e30e846506e904662728b4882271a2417f8222815f093c2d9408186fe044c04085070b55020605784e90226017464b811b023217e438b8a8d04ca11fc04082a2823702bc0898c970c1e14b42fb84e900ba0464546811b134a08e208dc71703e602a4219411982260dfc28485aa82271b7484b852d0a624bec298852d0dba425c089807b065e023c4da411383f61ccc3469152815f02bc706832925fd02be05786e5212e1a2417f8112815f1b841bf864106160c2405786890ff6090c4de411386160c24370871706fe13a437a8de905c502be4d286e106fe190418683090dca1a34057861708c204641dd811282331b9434689a5061a1b84057861706fe190423082ff0779045e2e688bd26cd04561328de70d99044e3fd82d482231f4c086c9a5277a0e74016868504ca05dc30986e51491041e2f7864d0535041602c8e1f13f208cc0634103a43207e402c40f98d3e2d3405e8b4e8087010c50a40f783f2481a07ac37f27c103c623e82f481df4bcc0cd40e98b92152c99640e7951e26ec13c82731f95039607280e7210209ec84340e784e209b484540e5a0f641dc13a907c81c7453c23e40cf8efe0e9c07040cd800a1c82064c6792025031e0958a5a817f0ab42f288fd034233bc99f403b80760bea05ec12b0acd02c60c0863080ff1b5c03f40938b2a024a056c59b079d02a645f8122814b1614377407f8d9e01fa049c683092d02262c78f0e810b1ccc04492f88107002c5a940719d6e06b2033c1a10093019c5c4807100922e34383890c80e301245c680710a5e2dba038cb310336019c5c4807114be2b145a1828b00922e3429c853d16a2020c5c78079101e20842b28b8723ee42fc008877d1b921c9a041c19b00ce2e240388a5f158a2d0c145921526622e1c90c823f0cb242b2038c067171201c45c391f707d601245c686850bea01d44b690bf0e6a1c1c562819b0cfa1cac3788cef124e478424a833b09be00947058b6e80e3066c0388ac5239e066c0248b8d00122dec7bc8b6f1b860fd429c8b5080e32b145b080ab0c0201245c68a5f239e08fc0388b510a8a15345b7803302561aa2038c3f30cb23d9c4cd90bc80cf020c038868500922e3452f8b510ca6019a038ca5f01062d44329819b170e4864038918b015a2d0a041c0490a722e32033c52f0a7a2dbc09b803310b604ac0334071958a0a2c30085f300922e3452f92190c9a1f9c4b2887d0d221a4c401881f171e01c47688b3080932b140528b890106) (ReplayFast.packedGroup 6 0x369c02ac2ff0de60d7c1378055120616942b481291489015634889d4809f0bfc3798005047e00d417286f314c1012637886f3047e0d5465a8d7900020924137804e807300d417f86f30de2012411f853b00720b946c58249009f032c530404b8de2261a024c6d306c200d617f80491bce1bcc37a826904ca007c0188035009614ec09c804f195632d402c8333077632845558ca6809f14ec17f8055000a013a02ac2ff0de61bc412480331af233e40b5816707760ccc689404f8de6376c6c58333077620cc02c404b8de61bc437a8743002e00e420f8dfb198a189c2228e0680930994080801f011a14ec8d14017809214d402780490a7a012403580490a5e2ca40338055002e012401288930c0200cc0248a5700961bc40398145042204dc07c807103f21ccc81e90ab076e3ef2039c04914ae012c82d8071969a18040198211026e03e40fc859b083204343398fbf1ff609fc1dd8fe880ab2d54025804900e601c404282a500aa1bfc1bf819b0be61a4c043825b169e020c5a9823b0cf2086c43388c3139e20142ab8a570f02077417f82b30431021e024801503362d2c33d80550d26021437f807116a608ec10d880505060e04089408594ae020c5a98abd00e201cc0834083802a012200bc049002a005a038c0490982164c2a08b4c80d700545a9404b80d6295c0388b550e961d2439e80490c9a012a038c04900d6224c3a4873d002a03d45a9823f09fa01c404185350091020e024801516a61d2439e874b2482224c1a980330a5e106410881371fa63ecc0fc89c280e3012400a87490e7a03d411f835314ae2bfc1dd818f11ee0eec52b8049002a1d2439e80f5047e0d4c57f818f16a613f402780710c56098a038c3bb00e242147e740718e921cf4024874b248203d416983bb06a600cc03882f9157901c60248015009e0212035c04f00921d2439e801501ea2d4c02a8a57047e13f4035870711260d4c019807115fe3a940418fd502ce4094042c1410b5d020e485804880e30d4c3a4873d01ea005411f86f120fa01c40418a0501623f540b29024810728bc9d8818e80e31d2c3a4873d010501ae024801516a61d2439e80f509fa08fc85b83530092013c3a58a570e921cf407a8015047e2d4c27e90b700aa005c378803300d601c4041c3af11f2329485c8a2f218e146434d407184d2063c977809080d7295c57f83bb04d2063a02ac049002a1a7a027c70b0091012e6398b5280932d64024804b00e6066c041860101921a7a025cb59009201cc39c804b16a6032c06688b30a563d6c5a6404b801601262608b5903421bac039804b019a22cc02487de80972d64034807316521bf438e8049826a2af201ec6870b3e014c9a083d526a645da017c015007a14e428a801700922bfc01782cc809314e400b803d0a2a0d4c2a38191084900f681a83b120d100be297841880270684009402191fa14c42818020805b01a40cd804911522ae2010c68b007a16842f184110941006e39687ee802703f40178021010a1d4400d843f00961cb4375802d019a004c45980670b0621643ef402d809e021404380690ea2006c21f804b0196123c02a80cb0e3211ec38d88b310a200b202ac52d0035013e29d801a805f14cc00d402da1222dc2010c099106217541cc8e970bae13dc1bd83c1010a1c3c3c880fb196e03c4091830f0e3201c496d401b8342008400d848306bd006e010801b021e00b42e385c900d6026c5e1824a805b006c0878021005a253c35a83b30edd00b6010856906bd008604280870036032c033848f0dd61c7c45a8b7d10b2054200dc881073a206c00280870e320d7c00d8021005a0f7c51f8055094500b600b802d069e10ac2a7401b802e021c40d835f1102001438c843d005a0d3c00d808f262e013c304401b802e001440d8087087a1c64016834f06be006c4408ed113e60e7439887f7139a143c2a7832b082617fc524402d816618b200dc02d003600bc04e80a3048a031425183a3083d026e1f386b4810f265c34386a31a0e0d7a042c5cd010e27cc0658d11010a25d404d859b08e61b4436580ad0af21db436c903705f9026e4f980cb010a344459986fd080a014c0338b630b1a0fbc69e4087810a0d7c34389f31a22053a042c0850de60c8c688853b13de25ac1cf809b010e166c27385f5102d026e3878f99022e24642828a0e810f1c3c379873103062552042c087010a1bcc02987190a9e0c8c68885cd09de02a440b8749013502a615881a112d60e7c4f78d111eb219147cc409b8e1e1bcc39886110dd20c4c1bb4019803204ac5ae4087805602140298719010e102c2a74087a75600aa042c599010e03f203dc59909d64784677809b144e0b3a00ac70b002a1a140d080fd0cc601ec04280df0e29021600a800b0d0a080203dc0150d0a068433180fd0b961c5200ac53d0a721c2c6ae8303034203f434286f310b605b431c801514ae00cc594807b1d7e0ab439183bb0a5e05643508269010a121406d80bf1cca14a436f86e300ea30ec30a856304224d1c0019319024a248c25680eb09b202a4421897b021609347eb8fdc817f1c2c96480850d0a06840b686391aba01ec0ac86a104d214bc15683bb1d7e005452b885b0606158c09b80bf01be058467780c0817f1c2c3428d5d00f606840b68170810b1a1438581a102da18e40058d5d00f6)))) (q (q (ReplayFast.packedGroup 6 0x485a04bc005164102060028b7280df00144ed406b800a261a034c00513e9018e0028b00809b00145b44049800a2d22015c0051671009e0028b76804700144944021800a2c5200dc0051745004e0028acc8013299c002c0130012001404080090036004c06688bb0f7a012400280bf004200ac18b85e3025e005c093803301ee019a010c009064e1ccc009800519de47840a4401b834200e400980cd11661bac00d8009000a00840964013801214b40114009800a004c004868500461aec4354013804e004c004800503420132013c013004e2fc40048049004a01a405f81a100c601ac479802517e22f34034806f17ba44ca037c0690e3a31643418789178101ae5f8806900d62c8c56d878915c501ae0a988b9106a00940358a7d14de2c0a035cae511d62b42031c06900c62bf458f86a506b1018e5f8802500d244cc352817c804f0684024837b0012001400980690d0a0134035802b2216168c15f8063023637d46ae83af0766009a01ac0310579002600281a1019a22c48a388b310ba012401280130e321bac7dd819b012e002403787df15820d5c0cd8067025a00d40cf80390e661d7427786850c72386456486271b0216946a3409783363eec8dc8ace8013066c03381a1019a22cc375877315762b0404b80c1018a002401c40498016001606580c9018e0684009852d000a0122065c0c903420e4a064c58f018e14ac0334005819a22d400287f30dd606bc3ec40c780d2004c06480cb0b264b1406340cb800a2dc2064c1a1000a04d456340c7800a2e5a060cd251176215c459885d10a21b1205fc0c10b1e02fc53481a1148a01bc0cd40bf81fe02fa060c0bf0016019a05fc00514c1013601a8022800b06840cd80cb019a22cc43f800500261804814804d0df2032c00280cd116621fc81482310be219e43958895133a04fc03340b58aee00e2059c131151902b6399922b0365016e343805a81531ca40e240a38312281204ec0c7141100460088182813700442354099802205ca046c0112079021e0089398810b00444c44083802210a203dc011044901e6008883680e7004494440718022322a035c0111b7501960088f8c80bf00448c0405b80221d3a02cc0110dd101460cd8b95224a317482c402d8b3600e2011c049034201a4028800b0d0a00b485f91f7004633bc02f892707d6016c02c872080b700442cd8346805b01240d080690026002c3758bcd0e3622cc45c883500ce066c02d877323d600b202dc773148901664598851116a1bac01c819316de054409a8ac080a301240d086850c7201442fa8069008e16cc3f2405180921a149868719034203f400b85fb00d2189c0288059053e183c1fc813c80b3012434281a101fa17ec15f8069179a002c3c58611008e16cc35b8059023601ec5f884690a4d0166008850708ad014618192b28093005c00880cb166601440098b9714c2196c91888b3101a01241af8ac70d0e167c6dd8b4500ab01e40cd40498022004c0658b97246222d4599837f05fe1a240fb803900aa012401f8343168901563758b6307de2992028c01100262e5c530865b246222c48a3872900ce01441bf82ff0d120efc01c8733054e1d3c5b8859b16c60fc41f7825480a3004c5cb80670e521bf442c8994809f102420b85fe8097124c00b404187ea005a01cc19b00722e0c0098b8503422b0c02080670df2002c5be918514b901260088064808300e45c18013170a1be43948041000a066c4ce867d03422b0a020c0391706032c5be81a115862cbc0208b6d0016019c0098b850e521bf40248035009604d42c5404b802e196c52e4049801643440d08ac3002601245c24041801643440d08ac300262e14020804996be1a0c634404180262e147bc852316822dfc3c48a5c807314d429e80670a5e009429c801700822db407981f9002a2df41fa80390ce501060248751008101265c280b5002a2df201cc07d14b900d6342831713b2102c36484e30c79008e8fb90bf0342488a008c877006a1b2c00880230d9e14743214011806a004401186cb0da60d241d793c6806b004401a83bb069e0ccc01c8d6b1a5e00cc3a287470e8605a40b28cc518de11b201cc011006a0ccc1a783bb0de61bc4002803305fe08fc1248d551a2e05a40b28cab18de33e201ac0111bb6001417f86f30de208fc02d40118de60bfc11f86f10022376c6bc80690491004617f830319aa1b3c011930f01c201240e483190de608fc3a287470de21bd43a183af07760d540b185370a76009400b803500d2362c6978d6b1bd601440269219031a23e41c5831f08da331408480ed002100d637982ff047e1bc412480351b0a005c22988f9195500d637986f10521008e37982ff006a028404e80231e9e012c6c58dbd19d6004c15584211286251c4a086931c4100d6027803507ce1ab401c8bda806b1bd401a8101052a0bfc3a286f30de208fc0c0877d0f82494c1af82491b16034467c404f806a040418c80df0e864c62024c7470de205540af8355120900e626589d4806b0bfc37986d30de20c0c11f803500260c6412480a11122161c6b940358de200e437982ff047e1bd401a8033049232ac6bc83bb1aaa05ac4b8403585fe00d401c80490de608fc0028d8b05fe00d401c80490de601340278005006a1b2c3698cc500b20d1400083b300a9016600280350776) (q (ReplayFast.packedGroup 6 0x8fc07580fd000e1a1c2cf85df19f601ec0388bc2800f002c0d08005047e03ac07e80cd0832177c7e94005805e068400881a101c200346e4819b0062001c024800100361ca40358027002608c484980531dea19943f180230aaa00ac4208005056a1a148fb85f5012a36bc03a83eb03260072018c0ed0342000484980530336038402b8414800f01240d08013001a424c0cd823f0002006c0038665005500368498053000200c4012801b0e52068400687e3109a00240098005020e03b401b8d7b00ce009c01a8049033e028c38980e1010e42a2006c009006e35ec000801b0e5200c4033806b004e068400980252126014c34290bf01da00d43f187d9009220fc4268807033e198401580a3001a1c5c2a7815700fe020c30b83eb080e013407a8092806f068407590bf01da000400d87290062004c012909300a61f7441c80350336038401d403583420042018c00b01d203f47e88537026d00a62d280388047009c029804a80430044064401d814617d400e8079080e033c1f4401d81460172008c00f005e00443488021003a01b485f401d8002014c00280eb003a470c06840218002015c076401180a600bc00790930002006c39488c3104a451c1bd801303360084008800901da041c62b80050d0a18e2010c381072a00f2008c02f0002014c007802700221a1485f82bf023500460cd800501d6007410d8041050610dc6bb83871245003e297800f002100760cd80bf0089005e728900701ee3ff2007c6850a5a0084986800f0a621f3c8fb9009010a1b5c2fc80d901aa037c31386b7067209ac0b0801d264d003e296852f004614ac01085310052003c0198d5d262e0d5494e8916801f14b429785310a3e1474014802102c2047400b81a100620a7461d85ed217e03b4964800111f637c400740178c1e0cec0578047002d00a62838531082e1a14986802311fa14b4297802109d2035c06f80290a3e07b40ad92ab0ee200dc61d822100b100a6069808b006635741aa8061122d008e01185310342140a011c50b0f9d003e0cd802b0026006c0248057001d008601f80150a6200fc0d0803300c60084206841108124c5c29580230052026c7c1866d01de21b405687528047000404f80a1037201a4037802308422c5c07680f500fa0142014c03f0d0a102438b84e9009e030c70c803102ba00d42838265011a0d32010c03f0d0a13a40d08717007e018c02f852b0c2e17e42fa80ed00e6032c014802080e700fc27481a10e2e018c02f86170bea1b94039850d0266108c0ae8035075604541a640738e7a02e202fccef047a04cc02f873f0a19018e01f8063007e105c8fb80ed034214ac00f802909d20c6c0658021804216840658001012e029c0cd804d00ce02cc8d94063882e1f3a028c19b1e1a3b2c34980c0807f14bc00840218e7e1c5c01080290ad6036c65d8d45024201cc1a68633013100a614e8d7680430e541cd80e2802300a42d081a1018e03740028531006614b40d080cb0e5a16842ce85810fc6215c008802100c603d427a4011819616042d0859d009a1cb405580670022268c29680f480530684274852b0a5e14c400280dd006600fc3408051005e0004033801b015216942d480290169014601780050d02000406e80c900ce006c6a481f9015221cc6a985a5016a118c028403f8a5e00fa008c52d002103f629b852b0a6a031207dc09d1c3e03cc2d940178eae005c3c14039833200e200bc447002d03e6229801681ef112c00b407d80fa005a079c659002d03c6228801681df154424040e38aa2482206dc551036100e62bc8038819f11e401c40cb8b3200e2051c4ef0071026e3998038810b000498c408189ea47149bb4053833619f401fc1a1002500f6905802a805f00bc29580da805f164c013401187e6005a000c91f00021c2c0088039007a019c2c18081123e038407f819b000a19e406e805301da17cc017870d20b21a44233803f0099020608f802f923e0004088891f00021c2c017891f00020c041bf88d9019d00be002801100a600f40cd80eb0102462c00280ed0c9a0022008c5cd123e27cc000c0010a5e004448e86870299004600087050022032c04280151eca038c20c8017005e014c39881e90e4a028c35a809b0af502160718001002a032c01780530e0a09a4008803d0b46021411f84190e4a063c1a982eb013a04dc7e981031f7d038e48e88f48023000429c800101de004438280530e6227bc04d811680231c14398801101c503be25f80cb8a72000204dc09b1fd9000602982690342032c02980ed033617cc03580f30056012400980e1060e19f4000870f01de03dc34887671e9a25ac07840f78ed21db434886c681df1a1c3b4876b074207c41d7885e8197013407f80cb01d3068407540cb800a19fc02980ed0bde00f403380090092163432683a480a71a8c35a87b327b603bc3bf83e6807b14d400580050a66066c00b860100a61f6c93a852b00721a44076864b007a032c483804c807b1c3c3bf859f01d200f2059c48508c6119c01c832d016503d62698016800b00145ca4051800a0142079c00502950256002809481e3001408c4057800a015a076c005173503ae002824881c3001489240db800a3172068c00527ad033600281428197001449d40c9800a0a4a063c00511b50316002884a8183001459240bf800a) (ReplayFast.packedGroup 4 0xc1a8853d0a6a019c09d8539051a093c047801f04c607e4007813701ca02747e24011855a000a005ca6100820202003c74b0e9a001a004c00306a20024720827723da3ed2004c00306a20eec8f68174800f000c1a980050e16003c046905b22c200240058007008621e400680030002005444f823f020a0e1485c400d800603cc00a8e1e800f000c005800500e2458485583b706a6003c09b870b000d002e0018353001e001485583b7001204dc04e800306a600cc03381f91f92390407c8fc4801314e40014007907a05d435d823f02064222002c0030a72000c36a872506a61d0439887350e16001c001800f026e00540024007851a024457f83c4800b003c07d86948007003c0028003026e0d3c0d08007004a424c000801b002600ac00880090091000e0d08007004a0014849800100a6000c062801300360d3c394802b0e76205402a80110091000e00181a1000e009400290930002014c00880210092006c009802700ce1f8c39d80a50f9a215c40a802d01460154015834f0066022401491c0800706840038025000a424c000801100060314009801b069e012401580098cca066a001c001034200840038025000a424c02987e30f9a025403381c7000607e405b88e50176442c019801f069e098c0738008800f14cc00581a1000a))) (q (q (ReplayFast.packedGroup 3 0x4ec29a80670a7229845b88e1f172e01f405e809b005a016c03b80071c910016001800b000604ec29c807d0012001438580b11e150026001853500ce04ec29e8539001e003407980151c3e07e400484f4801b000c005c00f14b614d4033813b0a7200540054009800621d43dc887310a204ec0078535004a14e40b7807d01e2140452d4005800604ec29e853900262bfc004800500fa3c2a004c0030a7a04ec008853900262bfc1dd81f5001e04dc002807d001a00244904005800614f4008853900262bfc1d8800506a2003c09b8709013a294c7f980171f2e0c7428880651fbd004e001813b002214f40078137024a) (ReplayFast.packedGroup 2 0x60018001027614d4033800f004a14f429c800b00fa00345bc889f008200460fc8672801b000c396853500ce003c012813b001a0f8c4398d4903422b02006c0030a6a019c05e813a8017000c000853500ce04ec0078a5b017a29a2003c0030a6a14f43848a6b000e1c92004c0030a7a003c09b80150002)) (q (ReplayFast.packedGroup 1 0x29640cd810d01e62312000c0030a6a019c29c800501ea04ec00780250a7a00540008a5916ba2d8c03e804100320042000c009000e000404d802d00b5) (ReplayFast.packedGroup 0 0x434380030a6a019c29c800501ea003c012801516c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42966 : (runProg 6 (evenMask 217) (s42966,get4 s42966 0) p42966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h84 h87 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s42966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R Z7156 u116 116),(R u1 Z4 1)⟩,⟨(R u96 Z790 96),Z4704,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨Z2560,(R Z6634 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z163,Z3778,Z7412,Z163⟩,⟨(R Z994 u28 28),(R Z5128 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1922 u117 117),(R Z5859 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),Z6776,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4042,(R Z7676 u116 116),(R u71 Z366 71)⟩,⟨(R u120 Z1224 120),Z5266,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2162 u44 44),Z6136,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3031 57),(R Z6867 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1553,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1553,Z1553⟩,⟨Z2348,Z6376,Z2348,Z2348⟩,⟨Z3327,(R (R Z6999 u28 28) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,Z7203,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4792 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨Z2620,(R Z6710 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R Z7496 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5167 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u104 104),Z5962,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2850 u56 56),(R Z6801 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4168 u84 84),(R Z7753 u28 28),(R u65 Z430 65)⟩,⟨Z1360,(R Z5308 u117 117),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z6196 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6891 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z606 14),Z4352,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1591,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1591,Z1591⟩,⟨(R u126 Z2391 126),Z6428,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,Z7055,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7294,(R u1 Z39 1)⟩,⟨(R Z913 u84 84),Z4893,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,Z5725,Z1819,Z1819⟩,⟨(R Z2662 u116 116),Z6733,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R Z7550 u116 116),(R u7 Z306 7)⟩,⟨Z1108,(R (R Z5198 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z6012 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),(R Z6819 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z496,Z4236,Z496,Z496⟩,⟨Z1387,(R (R Z5332 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u108 Z2280 108),Z6252,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3199 126),Z6920,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4472,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5460 u117 117),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u107 Z2432 107),Z6492,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,Z3738,(R Z7338 u104 104),Z87⟩,⟨Z958,(R (R (R Z5082 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨(R (R Z1867 u104 104) u116 116),Z5777,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2723,Z6755,Z2723,Z2723⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3915,(R (R Z7595 u28 28) u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1139 7),Z5228,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z540,(R (R Z4275 u26 26) u90 90),Z540,Z540⟩,⟨(R Z1470 u30 30),(R (R Z5366 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z6316,Z2318,Z2318⟩,⟨Z3254,(R Z6941 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z736 71),Z4564,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5547 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6572,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3503,Z7104,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7170 u116 116),(R u1 Z10 1)⟩,⟨(R u96 Z803 96),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1746,Z5666,Z1746,Z1746⟩,⟨Z2584,(R Z6648 u116 116),Z2584,Z2584⟩⟩,⟨⟨(R Z188 u84 84),Z3784,(R Z7424 u28 28),(R Z188 u84 84)⟩,⟨Z1030,(R (R Z5134 u84 84) u117 117),Z1030,Z1030⟩,⟨Z1928,Z5878,Z1928,Z1928⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6782,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4127 u26 26) u84 84) u90 90),Z7698,(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5273 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2175 108),Z6160,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6872 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z586,(R (R Z4310 u26 26) u90 90),Z586,Z586⟩,⟨Z1569,(R (R Z5398 u26 26) u90 90),Z1569,Z1569⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6392,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3339,(R Z7025 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7222 u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z4797 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5698 u117 117),Z1788,Z1788⟩,⟨Z2634,Z6715,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z265 14),Z3837,(R Z7502 u28 28),(R u14 Z265 14)⟩,⟨Z1079,(R Z5173 u84 84),Z1079,Z1079⟩,⟨Z1975,Z5972,Z1975,Z1975⟩,⟨Z2868,Z6806,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z447 14),(R Z4184 u84 84),(R (R Z7762 u28 28) u104 104),(R u14 Z447 14)⟩,⟨Z1368,(R (R Z5315 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2241 107),Z6212,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6895,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z644,Z4380,Z644,Z644⟩,⟨(R Z1605 u87 87),Z5423,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2404,(R Z6444 u116 116),Z2404,Z2404⟩,⟨Z3388,Z7060,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,Z7299,(R u1 Z43 1)⟩,⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1825,Z5733,Z1825,Z1825⟩,⟨Z2668,(R Z6738 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),Z3876,Z7567,(R u7 Z315 7)⟩,⟨Z1118,(R (R Z5203 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6028,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z6823,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4254 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1391,(R (R Z5338 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u108 Z2285 108),Z6268,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3207 126),Z6924,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4484,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,(R Z6516 u104 104),Z2437,Z2437⟩,⟨Z3452,(R Z7080 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R (R Z7357 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1885,Z5821,Z1885,Z1885⟩,⟨Z2732,(R Z6759 u104 104),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3988 u26 26) u90 90),(R Z7616 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5248,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6092,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2964 121),Z6850,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z551,(R (R Z4284 u26 26) u90 90),Z551,Z551⟩,⟨Z1484,(R (R Z5371 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2323,Z6340,Z2323,Z2323⟩,⟨(R Z3258 u128 128),Z6959,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4624,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5562 u117 117),Z1706,Z1706⟩,⟨(R u108 Z2493 108),Z6592,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3517,Z7120,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7179,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4767 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5680,Z1755,Z1755⟩,⟨(R Z2607 u116 116),(R Z6668 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3799,Z7461,(R Z192 u84 84)⟩,⟨Z1044,(R Z5141 u84 84),Z1044,Z1044⟩,⟨Z1945,Z5918,Z1945,Z1945⟩,⟨Z2825,Z6790,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R Z4132 u84 84),(R (R Z7725 u104 104) u116 116),(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),Z5293,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6172,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z3057 121),(R Z6883 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z590 108),Z4322,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1578 u32 32),(R (R Z5403 u26 26) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u62 Z2365 62),Z6404,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z7042,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7262,(R u65 Z31 65)⟩,⟨Z864,Z4818,Z864,Z864⟩,⟨Z1792,(R Z5704 u117 117),Z1792,Z1792⟩,⟨Z2652,Z6720,Z2652,Z2652⟩⟩,⟨⟨Z289,Z3858,Z7513,Z289⟩,⟨(R Z1098 u30 30),(R Z5182 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),Z5984,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6810,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z481,Z4196,(R Z7780 u116 116),Z481⟩,⟨Z1373,(R (R Z5320 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6228 u116 116),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6900,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4396,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1638 96),Z5444,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2423 u43 43),Z6460,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,(R Z7066 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7308,(R u65 Z64 65)⟩,⟨Z926,(R Z5072 u84 84),Z926,Z926⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨Z2675,(R Z6743 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R Z7583 u104 104),(R u71 Z319 71)⟩,⟨Z1124,Z5208,Z1124,Z1124⟩,⟨Z2035,Z6036,Z2035,Z2035⟩,⟨(R u121 Z2952 121),Z6832,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4259 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 Z1427 96),(R (R Z5356 u26 26) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,(R Z6288 u116 116),Z2295,Z2295⟩,⟨Z3211,Z6932,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),Z4508,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),Z5522,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2441,(R Z6536 u28 28),Z2441,Z2441⟩,⟨Z3469,(R Z7085 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R Z7372 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,(R Z5094 u84 84),Z974,Z974⟩,⟨Z1895,(R Z5833 u117 117),Z1895,Z1895⟩,⟨Z2741,Z6766,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z341 7),Z4006,Z7636,(R u7 Z341 7)⟩,⟨Z1183,(R Z5254 u117 117),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6104,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6856,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z573,(R (R Z4290 u26 26) u90 90),Z573,Z573⟩,⟨Z1495,(R (R Z5376 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2334,Z6352,Z2334,Z2334⟩,⟨Z3263,Z6973,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z751 71),Z4648,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5583 u117 117),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R (R Z7135 u28 28) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,Z7193,(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R (R Z4787 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1759,Z5685,Z1759,Z1759⟩,⟨(R Z2612 u116 116),(R (R Z6684 u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,Z7489,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5151 u84 84),Z1054,Z1054⟩,⟨Z1957,Z5942,Z1957,Z1957⟩,⟨Z2839,Z6795,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),(R Z4144 u84 84),(R (R Z7743 u28 28) u104 104),(R u65 Z422 65)⟩,⟨Z1353,Z5301,Z1353,Z1353⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6180,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨Z599,Z4340,Z599,Z599⟩,⟨(R u96 Z1583 96),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u126 Z2380 126),(R Z6411 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z7050,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7276 u116 116),Z35⟩,⟨Z897,Z4848,Z897,Z897⟩,⟨(R u107 Z1805 107),Z5712,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,(R Z6726 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R Z297 u78 78),Z3862,(R Z7537 u116 116),(R Z297 u78 78)⟩,⟨Z1103,(R (R Z5193 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5996,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),Z6815,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4208,(R (R Z7810 u104 104) u116 116),(R Z490 u90 90)⟩,⟨Z1379,(R (R Z5325 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6240,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u62 Z3191 62),Z6906,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4405 u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1646 96),Z5449,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u107 Z2428 107),(R Z6476 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3434,Z7071,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,Z7332,(R u65 Z68 65)⟩,⟨Z940,(R (R (R Z5077 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨(R u108 Z1846 108),(R Z5749 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2682,Z6751,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z326 71),Z3886,(R Z7590 u28 28),(R u71 Z326 71)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨(R Z2053 u56 56),Z6048,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),(R Z6841 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,(R (R Z4268 u26 26) u90 90),Z531,Z531⟩,⟨Z1458,(R (R Z5361 u26 26) u90 90),Z1458,Z1458⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,⟨Z3231,Z6937,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),(R Z4540 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5528 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,(R Z6560 u28 28),Z2451,Z2451⟩,⟨Z3488,Z7096,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7399,Z159⟩,⟨Z982,(R Z5107 u84 84),Z982,Z982⟩,⟨Z1902,Z5842,Z1902,Z1902⟩,⟨(R u62 Z2777 62),Z6771,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4026,Z7661,(R u71 Z361 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5261,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6862,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z577,(R (R Z4296 u26 26) u90 90),Z577,Z577⟩,⟨Z1499,(R (R Z5381 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2344,(R Z6362 u28 28),Z2344,Z2344⟩,⟨Z3321,Z6985,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z771 14),Z4676,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1731,Z5656,Z1731,Z1731⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7145,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7158 u104 104),(R u1 Z5 1)⟩,⟨Z791,(R Z4716 u117 117),Z791,Z791⟩,⟨Z1741,Z5662,Z1741,Z1741⟩,⟨Z2576,(R Z6636 u104 104),Z2576,Z2576⟩⟩,⟨⟨Z164,Z3780,(R Z7413 u28 28),Z164⟩,⟨Z1023,(R Z5130 u84 84),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R Z5865 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6777 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4046,(R Z7689 u28 28),(R u71 Z368 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5267,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u108 Z2164 108),Z6144,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4306 u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1564,(R (R Z5395 u26 26) u90 90),Z1564,Z1564⟩,⟨(R u62 Z2351 62),Z6380,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,(R Z7011 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,Z7204,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4793 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5694 u117 117),Z1764,Z1764⟩,⟨Z2623,(R Z6712 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R Z7499 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5168 u84 84) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1972 u104 104),Z5964,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2856 120),Z6803,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4170 u84 84),(R (R Z7757 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1361,(R Z5309 u117 117),Z1361,Z1361⟩,⟨(R u107 Z2230 107),Z6200,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u108 Z3107 108),Z6892,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4356 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1592,(R (R Z5417 u26 26) u90 90),Z1592,Z1592⟩,⟨(R Z2396 u78 78),(R Z6432 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7295,(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4900 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,(R Z5728 u117 117),Z1821,Z1821⟩,⟨(R Z2663 u116 116),Z6734,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3873,(R (R Z7559 u104 104) u116 116),(R u7 Z309 7)⟩,⟨Z1112,(R (R Z5200 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),Z6820,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z499,(R Z4240 u117 117),Z499,Z499⟩,⟨Z1388,(R (R Z5333 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u108 Z2281 108),(R Z6256 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3204 126),Z6921,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4473,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5481,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u107 Z2433 107),Z6500,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3445,Z7076,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7341 u116 116),Z88⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,⟨Z2725,Z6756,Z2725,Z2725⟩⟩,⟨⟨Z334,(R Z3978 u84 84),(R Z7596 u28 28),Z334⟩,⟨(R u7 Z1141 7),(R Z5231 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z6076,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),(R Z6847 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R (R Z4276 u26 26) u90 90),Z546,Z546⟩,⟨(R Z1471 u30 30),(R (R Z5367 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z6324,Z2319,Z2319⟩,⟨Z3255,Z6947,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z739 71),(R Z4576 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5559,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6576,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3505,(R Z7105 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7173,(R u1 Z12 1)⟩,⟨(R u96 Z804 96),(R Z4754 u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1750,Z5667,Z1750,Z1750⟩,⟨Z2585,Z6652,Z2585,Z2585⟩⟩,⟨⟨Z189,Z3786,(R Z7442 u116 116),Z189⟩,⟨Z1032,(R Z5136 u84 84),Z1032,Z1032⟩,⟨Z1931,Z5886,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z6783 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7712,(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5285,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2177 108),(R Z6162 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3048 121),(R (R Z6876 u104 104) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4311 u26 26) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1571,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1571,Z1571⟩,⟨(R u62 Z2360 62),(R Z6394 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R (R Z7029 u104 104) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7224,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4798 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),Z5700,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2635,Z6716,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z267 14),Z3839,Z7503,(R u14 Z267 14)⟩,⟨Z1082,(R Z5177 u84 84),Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z5974,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6807,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4185 u84 84),Z7769,(R u14 Z453 14)⟩,⟨Z1369,(R (R Z5316 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6216 u104 104),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z646 u78 78),Z4390,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1633 96),Z5424,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2409,Z6448,Z2409,Z2409⟩,⟨Z3390,Z7061,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,Z7300,(R u1 Z45 1)⟩,⟨Z919,(R Z5065 u84 84),Z919,Z919⟩,⟨Z1828,(R Z5734 u117 117),Z1828,Z1828⟩,⟨Z2669,Z6740,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R Z7568 u28 28),(R u7 Z316 7)⟩,⟨Z1119,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6029,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6824 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4255 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1392,(R (R Z5352 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u108 Z2286 108),Z6272,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3208 126),Z6925,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4494,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5495 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z6524,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u87 87),(R Z5088 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1888,Z5822,Z1888,Z1888⟩,⟨Z2735,Z6761,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z3990,(R (R Z7625 u104 104) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5250,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6094 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6851 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z557,(R (R Z4286 u26 26) u90 90),Z557,Z557⟩,⟨Z1485,(R (R Z5372 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2325,(R Z6342 u116 116),Z2325,Z2325⟩,⟨(R Z3259 u128 128),(R Z6961 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4636 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6594 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3519,(R Z7126 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z7185,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z4768 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5681,Z1756,Z1756⟩,⟨(R Z2608 u116 116),Z6672,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z194,Z3801,(R Z7469 u104 104),Z194⟩,⟨Z1046,(R Z5142 u84 84),Z1046,Z1046⟩,⟨Z1948,Z5926,Z1948,Z1948⟩,⟨Z2836,(R Z6791 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),(R Z4133 u84 84),(R (R Z7736 u28 28) u104 104),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),(R Z5294 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6174,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6884,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4324,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1579,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1579,Z1579⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6408,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3355,(R Z7043 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z7265,(R u65 Z32 65)⟩,⟨Z877,(R Z4822 u117 117),Z877,Z877⟩,⟨(R u107 Z1796 107),Z5709,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2655,Z6722,Z2655,Z2655⟩⟩,⟨⟨(R Z294 u78 78),Z3859,Z7515,(R Z294 u78 78)⟩,⟨(R Z1100 u30 30),(R Z5185 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1986 7),Z5988,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6811,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4197,(R Z7798 u104 104),(R (R Z487 u78 78) u90 90)⟩,⟨Z1375,(R (R Z5321 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6232,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6901,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z651,Z4397,Z651,Z651⟩,⟨(R u96 Z1640 96),Z5446,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2425,Z6464,Z2425,Z2425⟩,⟨Z3427,Z7068,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7309,(R u65 Z65 65)⟩,⟨Z932,(R (R (R Z5073 u26 26) u84 84) u90 90),Z932,Z932⟩,⟨Z1837,Z5742,Z1837,Z1837⟩,⟨Z2676,Z6745,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R Z7586 u116 116),(R u71 Z320 71)⟩,⟨Z1125,Z5210,Z1125,Z1125⟩,⟨Z2041,Z6038,Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z6834 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z525,(R (R Z4260 u26 26) u90 90),Z525,Z525⟩,⟨(R u96 Z1439 96),(R (R Z5357 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2299,Z6292,Z2299,Z2299⟩,⟨Z3228,Z6933,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z716 7),Z4516,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),Z5524,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2443,(R Z6544 u28 28),Z2443,Z2443⟩,⟨Z3471,Z7087,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R Z7378 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5101 u84 84),Z976,Z976⟩,⟨Z1897,(R Z5834 u117 117),Z1897,Z1897⟩,⟨Z2743,Z6767,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z342 7),Z4010,(R Z7641 u116 116),(R u7 Z342 7)⟩,⟨(R Z1203 u32 32),Z5256,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6106,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6857,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z574,(R (R Z4291 u26 26) u90 90),Z574,Z574⟩,⟨Z1496,(R (R Z5377 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨Z754,(R Z4660 u117 117),Z754,Z754⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6604,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R Z7140 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,Z7195,(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R (R Z4788 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,Z5686,Z1760,Z1760⟩,⟨Z2613,(R Z6688 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,Z7490,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u87 87),(R (R Z5153 u84 84) u117 117),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1959,Z5956,Z1959,Z1959⟩,⟨Z2842,(R Z6796 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u84 84),(R (R Z7746 u28 28) u116 116),(R u65 Z424 65)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6184,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6888,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z602 14),Z4344,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 Z1585 96),(R (R Z5410 u26 26) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2382 126),(R Z6412 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z7051 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z7285 u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z909,(R Z4879 u117 117),Z909,Z909⟩,⟨(R u107 Z1808 107),(R Z5713 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,Z6728,Z2659,Z2659⟩⟩,⟨⟨(R Z298 u78 78),Z3863,Z7540,(R Z298 u78 78)⟩,⟨Z1105,(R (R Z5194 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6000,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R Z6816 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4212,(R Z7821 u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨Z1381,(R (R Z5326 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6244,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6907 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4408 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1649 96),(R Z5450 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2429,Z6484,Z2429,Z2429⟩,⟨Z3436,(R Z7072 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7333 u28 28),(R u65 Z69 65)⟩,⟨Z941,(R (R (R Z5078 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨Z1848,Z5761,Z1848,Z1848⟩,⟨Z2686,Z6752,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z327 71),Z3895,(R Z7591 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5218 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),Z6052,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),(R Z6842 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4271 u26 26) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1461,(R (R Z5362 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2310,Z6304,Z2310,Z2310⟩,⟨(R Z3232 u64 64),Z6938,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4548,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5534,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R (R Z6562 u28 28) u116 116),Z2454,Z2454⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3764,Z7400,Z160⟩,⟨Z983,(R Z5110 u84 84),Z983,Z983⟩,⟨Z1919,(R Z5843 u117 117),Z1919,Z1919⟩,⟨(R u62 Z2780 62),Z6772,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4030,Z7667,(R u71 Z362 71)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5262,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2145,Z6116,Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z578,(R (R (R Z4297 u26 26) u90 90) u117 117),Z578,Z578⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5390 u26 26) u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2345,(R Z6364 u28 28),Z2345,Z2345⟩,⟨Z3322,(R Z6990 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z773 14),(R Z4680 u117 117),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1734,Z5657,Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z6622 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z7150 u116 116),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7161 u116 116),(R u1 Z6 1)⟩,⟨(R u96 Z794 96),(R Z4720 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1743,Z5664,Z1743,Z1743⟩,⟨Z2581,Z6644,Z2581,Z2581⟩⟩,⟨⟨Z165,Z3782,(R Z7418 u104 104),Z165⟩,⟨Z1027,(R Z5132 u84 84),Z1027,Z1027⟩,⟨Z1924,(R Z5871 u117 117),Z1924,Z1924⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6780,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4124 u84 84),(R Z7690 u28 28),(R Z386 u104 104)⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R Z6869 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z584,(R (R Z4307 u26 26) u90 90),Z584,Z584⟩,⟨Z1566,(R (R Z5396 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u62 Z2354 62),(R Z6382 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,(R Z7017 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7213 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4794 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨Z2630,Z6713,Z2630,Z2630⟩⟩,⟨⟨Z247,Z3833,Z7500,Z247⟩,⟨Z1076,(R Z5171 u84 84),Z1076,Z1076⟩,⟨(R Z1973 u104 104),Z5968,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2857 120),(R Z6804 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z436,(R Z4172 u84 84),(R (R Z7760 u28 28) u104 104),Z436⟩,⟨(R Z1363 u28 28),Z5312,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),Z6204,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6893,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4364,Z625,Z625⟩,⟨Z1595,Z5419,Z1595,Z1595⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3385,(R Z7058 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5731,Z1822,Z1822⟩,⟨(R Z2664 u116 116),Z6735,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3874,(R Z7564 u116 116),(R u7 Z312 7)⟩,⟨Z1114,(R (R Z5201 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z6022 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6821,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,Z4248,Z514,Z514⟩,⟨Z1389,(R (R Z5334 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u108 Z2282 108),Z6260,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3205 126),(R Z6922 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4475,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5484 u117 117),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u107 Z2434 107),Z6508,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,(R Z7077 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R Z7353 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1876,Z5817,Z1876,Z1876⟩,⟨Z2726,Z6757,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z335 7),Z3982,Z7605,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5234,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z6080,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z6848,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4282 u26 26) u90 90),Z547,Z547⟩,⟨(R Z1472 u30 30),(R (R Z5368 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,Z6328,Z2320,Z2320⟩,⟨Z3256,Z6950,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z740 71),Z4584,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6580,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3506,Z7107,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7176,(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z4756 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1752,(R Z5668 u117 117),Z1752,Z1752⟩,⟨Z2586,(R Z6656 u104 104),Z2586,Z2586⟩⟩,⟨⟨(R Z190 u84 84),Z3787,(R Z7444 u28 28),(R Z190 u84 84)⟩,⟨Z1038,(R Z5137 u84 84),Z1038,Z1038⟩,⟨Z1937,Z5894,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6786,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4130 u84 84),(R Z7713 u104 104),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5288 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z6164 u116 116),Z2187,Z2187⟩,⟨(R u121 Z3055 121),(R Z6877 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4312 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1574 u32 32),(R (R Z5401 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2362 62),(R Z6396 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z7037,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7227,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4799,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5701,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2637,Z6717,Z2637,Z2637⟩⟩,⟨⟨Z270,Z3840,(R Z7510 u116 116),Z270⟩,⟨Z1086,(R Z5178 u84 84),Z1086,Z1086⟩,⟨Z1977,Z5976,Z1977,Z1977⟩,⟨(R u120 Z2908 120),(R Z6808 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4187 u84 84),Z7776,(R u14 Z458 14)⟩,⟨Z1370,(R (R Z5317 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6224,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6898,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4392,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1634 96),(R Z5427 u117 117),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2411,Z6452,Z2411,Z2411⟩,⟨Z3422,Z7062,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7301,(R u65 Z62 65)⟩,⟨Z922,(R Z5067 u84 84),Z922,Z922⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨Z2670,Z6741,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5206 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z6826,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4256 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,(R (R Z5353 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u108 Z2288 108),(R Z6276 u104 104),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3209 126),Z6926,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4496,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2439 107),(R Z6528 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3456,Z7083,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R Z7361 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z5091 u84 84),Z971,Z971⟩,⟨Z1893,(R Z5824 u117 117),Z1893,Z1893⟩,⟨Z2738,(R Z6762 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),Z3992,(R Z7632 u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5252,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z6096 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6853,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4288 u26 26) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1487,(R (R Z5374 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2330,(R Z6344 u116 116),Z2330,Z2330⟩,⟨(R Z3260 u128 128),Z6964,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,Z5571,Z1717,Z1717⟩,⟨Z2507,(R Z6596 u116 116),Z2507,Z2507⟩,⟨Z3521,(R Z7128 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,Z7191,(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R (R Z4784 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1757,Z5682,Z1757,Z1757⟩,⟨(R Z2610 u116 116),(R Z6680 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R Z7472 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z5143 u84 84),Z1047,Z1047⟩,⟨Z1949,Z5930,Z1949,Z1949⟩,⟨Z2837,Z6793,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),(R Z4136 u84 84),(R (R Z7739 u28 28) u116 116),(R u65 Z418 65)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6176,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z592 108),Z4328,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u96 Z1580 96),(R (R Z5406 u26 26) u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6409 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R Z7273 u104 104),(R u65 Z33 65)⟩,⟨(R Z885 u26 26),Z4841,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1797,Z5710,Z1797,Z1797⟩,⟨Z2656,Z6724,Z2656,Z2656⟩⟩,⟨⟨(R Z295 u78 78),Z3860,(R Z7520 u116 116),(R Z295 u78 78)⟩,⟨(R Z1101 u30 30),(R Z5186 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6812,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4200,Z7800,(R Z488 u78 78)⟩,⟨Z1376,(R (R Z5322 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6234,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6903,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z653 14),Z4400,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1643 96),Z5447,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2426 u43 43),Z6468,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,Z7069,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7320,(R u65 Z66 65)⟩,⟨Z935,(R (R (R Z5074 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨(R Z1839 u44 44),(R Z5743 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2680,(R Z6746 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R Z7588 u28 28),(R u71 Z322 71)⟩,⟨Z1126,Z5211,Z1126,Z1126⟩,⟨Z2048,Z6040,Z2048,Z2048⟩,⟨(R u121 Z2954 121),(R Z6837 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4266 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2304,Z6294,Z2304,Z2304⟩,⟨Z3229,Z6934,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z719 7),Z4524,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),Z5526,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2444 107),(R Z6548 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,(R Z7093 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7381 u116 116),Z141⟩,⟨Z977,(R Z5103 u84 84),Z977,Z977⟩,⟨Z1898,Z5838,Z1898,Z1898⟩,⟨Z2744,Z6768,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),Z4018,(R Z7646 u28 28),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),Z5258,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z6108,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z575,(R (R Z4292 u26 26) u90 90),Z575,Z575⟩,⟨Z1497,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1497,Z1497⟩,⟨Z2339,Z6356,Z2339,Z2339⟩,⟨Z3318,(R Z6980 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1726,Z5653,Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z6610 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z7142,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R Z7197 u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z4789 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5688,Z1761,Z1761⟩,⟨Z2618,(R Z6704 u116 116),Z2618,Z2618⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5156 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z427 65),(R Z4160 u84 84),(R (R Z7749 u28 28) u104 104),(R u65 Z427 65)⟩,⟨Z1358,(R Z5303 u117 117),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6188,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6889,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4348,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u96 Z1586 96),(R (R Z5411 u26 26) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2386 126),Z6416,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z7053,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R Z7290 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4882,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z5715,Z1814,Z1814⟩,⟨(R Z2660 u116 116),(R Z6729 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R Z7544 u116 116),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5196 u26 26) u90 90),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4216,(R (R Z7825 u104 104) u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨Z1384,(R (R Z5328 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6245,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3197 126),Z6918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z663 14),Z4416,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5452,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2430,(R Z6486 u116 116),Z2430,Z2430⟩,⟨Z3437,Z7073,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7334,(R u65 Z70 65)⟩,⟨Z942,(R (R (R Z5080 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨(R u108 Z1853 108),Z5763,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2689 u56 56),Z6753,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3911 u26 26) u90 90),(R (R Z7592 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5221,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),Z6056,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2958 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4272 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1464,(R (R Z5363 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2313,Z6308,Z2313,Z2313⟩,⟨(R Z3233 u64 64),Z6939,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4552,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5538 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R (R Z6564 u28 28) u116 116),Z2463,Z2463⟩,⟨Z3498,Z7098,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3775,(R Z7409 u116 116),Z161⟩,⟨Z986,(R (R Z5111 u84 84) u117 117),Z986,Z986⟩,⟨(R Z1920 u117 117),Z5855,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),Z6773,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4034 u117 117),(R Z7668 u104 104),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),Z5263,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2157 u44 44),Z6120,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3022 57),(R Z6864 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z579 108),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1535 126),(R (R Z5391 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6368,Z2346,Z2346⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z776,Z4688,Z776,Z776⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z7153 u104 104),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R (R Z7165 u104 104) u116 116),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),Z4732,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1744,Z5665,Z1744,Z1744⟩,⟨Z2582,(R Z6646 u116 116),Z2582,Z2582⟩⟩,⟨⟨Z166,Z3783,(R Z7421 u116 116),Z166⟩,⟨Z1028,(R Z5133 u84 84),Z1028,Z1028⟩,⟨Z1925,Z5874,Z1925,Z1925⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6781,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z387,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7695 u28 28) u116 116),Z387⟩,⟨(R u57 Z1248 57),Z5271,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),(R Z6152 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3046 121),Z6871,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4308 u26 26) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1568,(R (R Z5397 u26 26) u90 90),Z1568,Z1568⟩,⟨(R u62 Z2356 62),(R Z6384 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,(R Z7020 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7217 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z5697,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,Z6714,Z2632,Z2632⟩⟩,⟨⟨(R u14 Z262 14),Z3835,Z7501,(R u14 Z262 14)⟩,⟨Z1077,(R Z5172 u84 84),Z1077,Z1077⟩,⟨(R Z1974 u104 104),Z5970,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2859 120),Z6805,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z440,(R (R Z4176 u84 84) u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),Z440⟩,⟨(R Z1364 u28 28),(R (R Z5313 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),Z6208,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3124,Z6894,Z3124,Z3124⟩⟩,⟨⟨Z641,Z4376,Z641,Z641⟩,⟨Z1598,Z5420,Z1598,Z1598⟩,⟨Z2403,(R Z6442 u116 116),Z2403,Z2403⟩,⟨Z3386,Z7059,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7298,(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5062 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z5732,Z1824,Z1824⟩,⟨Z2665,Z6737,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R Z7566 u116 116),(R u7 Z314 7)⟩,⟨Z1116,(R (R Z5202 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z6024 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4252,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1390,Z1390⟩,⟨(R u108 Z2284 108),Z6264,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3206 126),Z6923,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4476,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2435,Z6512,Z2435,Z2435⟩,⟨Z3451,Z7079,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R Z7356 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,(R Z5819 u117 117),Z1879,Z1879⟩,⟨Z2729,Z6758,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3986 u26 26) u90 90),(R Z7613 u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5247,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z6084 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z6849,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R (R Z4283 u26 26) u90 90),Z548,Z548⟩,⟨Z1475,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1475,Z1475⟩,⟨Z2322,(R Z6332 u104 104),Z2322,Z2322⟩,⟨Z3257,(R Z6957 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),Z4588,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5561,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2487 108),(R Z6584 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3509,(R Z7108 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7178 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R Z4762 u84 84),Z811,Z811⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨Z2596,Z6664,Z2596,Z2596⟩⟩,⟨⟨(R Z191 u84 84),Z3789,(R (R Z7451 u28 28) u116 116),(R Z191 u84 84)⟩,⟨Z1041,(R Z5138 u84 84),Z1041,Z1041⟩,⟨Z1943,Z5898,Z1943,Z1943⟩,⟨(R u126 Z2818 126),(R Z6788 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4131 u84 84),(R Z7716 u116 116),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),Z5292,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6168,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6881 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z589,Z4316,Z589,Z589⟩,⟨(R Z1577 u32 32),(R (R Z5402 u26 26) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6400,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7255 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z859,Z4801,Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z5703 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2651,Z6719,Z2651,Z2651⟩⟩,⟨⟨Z285,Z3854,(R Z7512 u28 28),Z285⟩,⟨Z1088,(R Z5181 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5980,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6809,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4192 u26 26) u90 90),(R Z7777 u104 104),Z470⟩,⟨Z1372,(R (R Z5319 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6226 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z649 u78 78),Z4393,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1637 96),Z5430,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2415,(R Z6456 u28 28),Z2415,Z2415⟩,⟨Z3424,(R Z7063 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R Z7302 u104 104),(R u65 Z63 65)⟩,⟨Z924,(R (R Z5069 u84 84) u117 117),Z924,Z924⟩,⟨Z1831,(R Z5739 u117 117),Z1831,Z1831⟩,⟨Z2674,Z6742,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),Z3879,Z7581,(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5207 u26 26) u90 90),Z1123,Z1123⟩,⟨(R Z2024 u104 104),Z6032,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6829 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z522,(R (R Z4258 u26 26) u90 90),Z522,Z522⟩,⟨(R u96 Z1426 96),(R (R Z5355 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2294 108),Z6284,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6927 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4500 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),Z5521,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2440 107),Z6532,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3458,Z7084,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,Z7367,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z5092 u84 84),Z973,Z973⟩,⟨Z1894,(R Z5828 u117 117),Z1894,Z1894⟩,⟨Z2740,Z6764,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z340 7),Z4002,(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨Z1182,Z5253,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6100,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6854 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4289 u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1490,(R (R Z5375 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2332,Z6348,Z2332,Z2332⟩,⟨(R Z3261 u128 128),(R Z6972 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4646,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,(R Z5573 u117 117),Z1718,Z1718⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7130 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R Z7192 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4785 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5683 u117 117),Z1758,Z1758⟩,⟨Z2611,(R (R Z6682 u104 104) u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R (R Z7481 u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z5144 u84 84) u117 117),Z1049,Z1049⟩,⟨Z1950,(R Z5934 u104 104),Z1950,Z1950⟩,⟨Z2838,Z6794,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),(R Z4142 u84 84),(R Z7741 u28 28),(R u65 Z421 65)⟩,⟨Z1352,(R Z5299 u117 117),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6178,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6886,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z593,Z4332,Z593,Z593⟩,⟨(R u96 Z1582 96),(R (R Z5407 u26 26) u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2377 126),(R Z6410 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z7048 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,Z7275,(R u65 Z34 65)⟩,⟨Z887,Z4842,Z887,Z887⟩,⟨(R u107 Z1799 107),Z5711,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2657,Z6725,Z2657,Z2657⟩⟩,⟨⟨Z296,Z3861,(R (R Z7529 u28 28) u116 116),Z296⟩,⟨(R Z1102 u30 30),(R (R Z5189 u84 84) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6813 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4205,(R Z7801 u116 116),(R (R Z489 u78 78) u90 90)⟩,⟨Z1378,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6236,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u62 Z3181 62),Z6905,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z654 14),Z4404,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1644 96),Z5448,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2427 u43 43),Z6472,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,Z7070,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R Z7322 u28 28),(R u65 Z67 65)⟩,⟨Z938,(R (R (R Z5076 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨(R Z1844 u44 44),(R Z5748 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2681,Z6748,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R Z7589 u28 28),(R u71 Z324 71)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨Z2052,Z6044,Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z6840 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4267 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1447,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1447,Z1447⟩,⟨Z2306,Z6296,Z2306,Z2306⟩,⟨Z3230,(R Z6936 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z720 7),Z4528,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2446 107),(R (R Z6552 u28 28) u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3475,Z7095,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7398,Z158⟩,⟨Z980,(R Z5105 u84 84),Z980,Z980⟩,⟨Z1899,(R Z5839 u117 117),Z1899,Z1899⟩,⟨Z2772,Z6770,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),Z4022,(R (R Z7650 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5260,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2128 121),Z6112,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z6861 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4294 u26 26) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1498,(R (R Z5380 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2342,Z6360,Z2342,Z2342⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z762 14),Z4672,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1729,Z5655,Z1729,Z1729⟩,⟨(R u121 Z2541 121),(R Z6612 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7143 u116 116),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7200 u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4791 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,(R Z5689 u117 117),Z1762,Z1762⟩,⟨Z2619,Z6708,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,Z7494,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5165 u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1969,Z5960,Z1969,Z1969⟩,⟨(R Z2848 u56 56),Z6800,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4162 u84 84),(R (R Z7752 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1359,Z5306,Z1359,Z1359⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6192,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6890,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4350,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1589 96),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2388 126),Z6424,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z7054,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7293,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4885 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z6732,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R Z7547 u104 104),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5197 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1996 7),Z6008,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4224,(R Z7830 u116 116),Z493⟩,⟨Z1386,(R (R Z5330 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u108 Z2279 108),Z6248,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3198 126),Z6919,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z674 14),Z4420,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5456,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2431,(R Z6488 u116 116),Z2431,Z2431⟩,⟨Z3439,Z7074,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z7337,(R u65 Z71 65)⟩,⟨Z943,(R (R (R Z5081 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨(R u108 Z1859 108),Z5766,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2722,(R Z6754 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z331 71),Z3914,(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5227,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z6064 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2959 121),(R Z6845 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4274 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1469 u30 30),(R (R Z5365 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,(R Z6312 u28 28),Z2316,Z2316⟩,⟨(R Z3234 u64 64),Z6940,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4560,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5541,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,(R Z6568 u28 28),Z2469,Z2469⟩,⟨Z3501,(R Z7102 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3776,Z7411,Z162⟩,⟨Z989,(R Z5127 u84 84),Z989,Z989⟩,⟨(R Z1921 u117 117),Z5856,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6774 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4035 u117 117),(R Z7671 u116 116),(R u71 Z365 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5264 u117 117),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2159 u44 44),Z6124,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3029 57),Z6866,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z580,(R (R (R Z4299 u26 26) u90 90) u117 117),Z580,Z580⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5392 u26 26) u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2347,Z6372,Z2347,Z2347⟩,⟨Z3326,(R (R Z6996 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z783 u32 32),(R Z4696 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1738,(R Z5659 u117 117),Z1738,Z1738⟩,⟨(R Z2556 u117 117),Z6632,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3550,Z7155,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42966 ok42966)
