import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s41254 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943833624) (lf 7305766418486741418004) (lf 90117)) (node (lf 125905692565637) (lf 9150566928849641881624) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 1026940568922259546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 1130534363252768862) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 119852807651339) (lf 6125057707475405668378) (lf 106507)) (node (lf 97318390243469) (lf 9371927868729675431980) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967005383) (lf 1130484879725854732) (lf 14967005383) (lf 14967005383)) (node (lf 140204310257855) (lf 8191075019440519381000) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 9060483144) (lf 6494001601647080685604) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 7822257256844736544822) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 1103478676064174106) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 8781559980984648679432) (lf 3457321) (lf 3457321))) (node (node (lf 981886983751221386) (lf 126453166194790) (lf 7453340386469849055280) (lf 981886983751221386)) (node (lf 12819341497) (lf 1116994970223116346) (lf 12819341497) (lf 12819341497)) (node (lf 8121032807) (lf 138001058709546) (lf 8121032807) (lf 8121032807)) (node (lf 3473755) (lf 909828289194442764) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 83571944194072) (lf 828747003898052630) (lf 1597575)) (node (lf 1035923583015338118) (lf 837764092583641132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1144050653250650208) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 8190984947447971807240) (lf 8523800631) (lf 8523800631))) (node (node (lf 647185) (lf 837769590141796359) (lf 765696606027989018) (lf 647185)) (node (lf 4228243495) (lf 100062001020980) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 1130525561656688652) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 7010510420318724866056) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 116557293027412) (lf 792723701350400036) (lf 48929945346069)) (node (lf 34638576115755) (lf 954863183003811894) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181492323) (lf 1130500274231050272) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7453151215494289850380) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 774702703623634968) (lf 111063023288394) (lf 2080595991)) (node (lf 4765294659) (lf 1117009263874179144) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609002) (lf 1130512369932877872) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 5903651739295679725588) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 94567328546860) (lf 7453232285785140805654) (lf 2483200005)) (node (lf 1333122666856742920) (lf 8486322023603420708908) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 5903633718300100444168) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 100064618692662) (lf 972862188887408666) (lf 1204243)) (node (lf 1369121227842879504) (lf 126450682888244) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232909905947) (lf 138001058529300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 7010555456314998652936) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 119856096346202) (lf 7969786164642314584102) (lf 101715094462601)) (node (lf 9224218816401005428890) (lf 1144014369366736950) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 125909316706469) (lf 134702523777060) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 7305604284502109274124) (lf 3244351) (lf 3244351))) (node (node (lf 8191210140627843104918) (lf 1143997876691959832) (lf 8781623064364780814404) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 1144039658134208584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110621361574202983892762670) (lf 16845832296) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3482023) (lf 7231844334202947633172) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 891795196571336726) (lf 319495)) (node (lf 837765199679471754) (lf 1035922479140896812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307415701) (lf 134702523547656) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 828747002958528520) (lf 1007725) (lf 1007725))) (node (node (lf 3556941843) (lf 1035930175722176523) (lf 891813892027105312) (lf 3556941843)) (node (lf 1387172460461703204) (lf 1144034160575987764) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224362949183415074970) (lf 1130496975025029142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 7969849198544423469064) (lf 3195163) (lf 3195163))) (node (node (lf 7969822186296669536392) (lf 7114326027) (lf 7969903258232626429990) (lf 7969822186296669536392)) (node (lf 12819325111) (lf 1116994970222919738) (lf 12819325111) (lf 12819325111)) (node (lf 131407143526567) (lf 1130500274633703462) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 738667311682322444) (lf 3244363) (lf 3244363))) (node (node (lf 12013838499) (lf 954846689523990552) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1117009263874277460) (lf 15503777987) (lf 15503777987)) (node (lf 811091) (lf 107759992111172) (lf 811091) (lf 811091)) (node (lf 3391869) (lf 7305658332095684329492) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 819738704393715736) (lf 7305793440084505690132) (lf 286739)) (node (lf 125355399856260) (lf 83569998037016) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 9150621008329054142554) (lf 14698504387) (lf 14698504387)) (node (lf 991349) (lf 5534653800828964536328) (lf 991349) (lf 991349))) (node (node (lf 1155211) (lf 125353386082356) (lf 7305649328194964455450) (lf 1155211)) (node (lf 792728653582860428) (lf 1144008871808598060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621060294) (lf 1130491476795719692) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1148555360443547838) (lf 6272631650169745866760) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10256632915856673923078) (lf 126452897726536) (lf 7969741127546529169444) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 8486340043499488362550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070879) (lf 1130511268944838682) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 1071931485487693832) (lf 3260715) (lf 3260715))) (node (node (lf 1812111373) (lf 1117019160754192486) (lf 909823888732012592) (lf 1812111373)) (node (lf 12819308705) (lf 9371972912422530613306) (lf 12819308705) (lf 12819308705)) (node (lf 7047258185) (lf 1130514568553513002) (lf 7047258185) (lf 7047258185)) (node (lf 3244383) (lf 7969849200743446724620) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335443) (lf 1026904287253135384) (lf 6125039690877872898070) (lf 1335443)) (node (lf 3288653861) (lf 94564442865708) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 9372063007504822370404) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 5903624711100845686792) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 100064886849590) (lf 909828290133966874) (lf 1302667)) (node (lf 11879702695) (lf 1116992771199516724) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 1130485979774369812) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 7969741112153366380552) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 1035944471588290644) (lf 101166076461092) (lf 18143619751945)) (node (lf 11585104751532957909018) (lf 9150539923744552026166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 1130511269347491872) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 8412490000317058220056) (lf 882809987549134910) (lf 6375596055)) (node (lf 13624713411) (lf 1035947767908483144) (lf 13624713411) (lf 13624713411)) (node (lf 7315742821) (lf 1130525564072607792) (lf 7315742821) (lf 7315742821)) (node (lf 3408231) (lf 7010456383720266088468) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 837764092583575563) (lf 7453250300183650320406) (lf 10000343173)) (node (lf 58827831861283) (lf 837764093523214380) (lf 58827831861283) (lf 58827831861283)) (node (lf 46734814781461) (lf 1130485978969063432) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 828744803935240200) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570224147) (lf 1116992771199516683) (lf 6272640670563140157472) (lf 5570224147)) (node (lf 1450157) (lf 981901273039798324) (lf 1450157) (lf 1450157)) (node (lf 104576584825608357357961242) (lf 1130512368053829652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 7969786148149640167432) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349909) (lf 1035947770391609434) (lf 891813892429758502) (lf 101715631349909)) (node (lf 1548461) (lf 9371972910223507357750) (lf 1548461) (lf 1548461)) (node (lf 134155788124324) (lf 1103489671851704356) (lf 134155788124324) (lf 134155788124324)) (node (lf 3547567) (lf 6125039685380314759180) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 8043600154838469885976) (lf 8191264204709729747014) (lf 6509830161)) (node (lf 15369674949) (lf 136347495776328) (lf 15369674949) (lf 15369674949)) (node (lf 139654017630382) (lf 1103492972131467326) (lf 139654017630382) (lf 139654017630382)) (node (lf 3473779) (lf 8191075026037589147668) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 8781559988681230073878) (lf 1368199)) (node (lf 24741897609229) (lf 8043735273822407524396) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 1130511267736879112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 8191047997842755108872) (lf 2056381) (lf 2056381))) (node (node (lf 3556941829) (lf 102261695397899) (lf 7305766425083811184672) (lf 3556941829)) (node (lf 1499191) (lf 136347495694388) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1130512368188047382) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389))) (node (node (lf 3959644179) (lf 136348770959456) (lf 972868785957175334) (lf 3959644179)) (node (lf 12819292335) (lf 8412670162993851039802) (lf 12819292335) (lf 12819292335)) (node (lf 131407143297191) (lf 138001058676774) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 7305658327697637818380) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 83569997840408) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 9150611997831264501844) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669)) (node (lf 3506557) (lf 7453250299084138692628) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 83571943997464) (lf 8191264177221939052564) (lf 1106053)) (node (lf 3154436131) (lf 9150611964845915668504) (lf 3154436131) (lf 3154436131)) (node (lf 1663117) (lf 9372063002007264231514) (lf 1663117) (lf 1663117)) (node (lf 2040053) (lf 6124949611188743929864) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 126450682724363) (lf 828753601236353050) (lf 1155085)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 1108007568620961942) (lf 1130500272888872972) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 10671562903) (lf 9329000520) (lf 7010528450110397169700) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 981884780365283382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941))) (node (node (lf 1279072873855795212) (lf 136348770959466) (lf 891820490707484740) (lf 1279072873855795212)) (node (lf 12685025441) (lf 1116994970223198266) (lf 12685025441) (lf 12685025441)) (node (lf 59930565173323) (lf 138000118644778) (lf 59930565173323) (lf 59930565173323)) (node (lf 3408225) (lf 5682272796012252938260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 83569997447179) (lf 7305631311597431685142) (lf 1089541)) (node (lf 7046832167) (lf 1116987273641361452) (lf 7046832167) (lf 7046832167)) (node (lf 5704933395) (lf 137999045009434) (lf 5704933395) (lf 5704933395)) (node (lf 17114783927) (lf 828743704423596040) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 981884780365135883) (lf 7453340374375221149722) (lf 1433759)) (node (lf 12819226795) (lf 981886979388424244) (lf 12819226795) (lf 12819226795)) (node (lf 14564368537) (lf 1103472078591655956) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 6494019600652427411464) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421438472) (lf 116557561544788) (lf 891802893152731172) (lf 10330573015638421438472)) (node (lf 103916399648923) (lf 8486484158687564480566) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930430971941) (lf 1130525562998865952) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 5903651734897633214476) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 83567715975192) (lf 909831585313407038) (lf 12819112095)) (node (lf 14161600707) (lf 125351037239368) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 138001461477438) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 7969687075554907602964) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 954857684640038919) (lf 909828289865531414) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8412553061706957799468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 1130491476527284232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 7969669054559328321544) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 954865381221548043) (lf 7453232291282698944544) (lf 10403094675)) (node (lf 3557187619) (lf 116555346772020) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350171) (lf 134700107366420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 882806691161735176) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007061) (lf 1117012563684425818) (lf 101166210678822) (lf 119309428007061)) (node (lf 69823216705591) (lf 1116992771199942710) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 1130514568150859812) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 7231844329804901122060) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 7822257240352062128152) (lf 999907975907491910) (lf 1335331)) (node (lf 1026937276495052932) (lf 8412697198885266473044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 958547) (lf 134702925938750) (lf 958547) (lf 958547)) (node (lf 3424633) (lf 6272631656766815633428) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852274697) (lf 100064886702132) (lf 6272613645666841002010) (lf 40133852274697)) (node (lf 59926403915789) (lf 954857686116761644) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352199) (lf 1130514566271811592) (lf 14564352199) (lf 14564352199)) (node (lf 137455329837244) (lf 6272613635771236352008) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 117108257235077) (lf 1116994971498381370) (lf 7453376406470775062560) (lf 117108257235077)) (node (lf 65425170161703) (lf 1144039658134208564) (lf 65425170161703) (lf 65425170161703)) (node (lf 761941) (lf 137998776467478) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 7453376393276635529224) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 1035953267681312868) (lf 101166479114282) (lf 85232590957989897410068490)) (node (lf 17114325151) (lf 8412697184591615311930) (lf 17114325151) (lf 17114325151)) (node (lf 1071983720075411622) (lf 1130514568285077542) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490133) (lf 7453250294686092181516) (lf 3490133) (lf 3490133))) (node (node (lf 1351717) (lf 954846690329395224) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1117009263874359380) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219)) (node (lf 3408255) (lf 7453277320681902964756) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 954846693215076376) (lf 999880488116797460) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1116976278525526040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613965) (lf 1144039658134208608) (lf 1613965) (lf 1613965)) (node (lf 8523817079) (lf 7231754255613330292744) (lf 8523817079) (lf 8523817079))) (node (node (lf 11610988677) (lf 136348502523956) (lf 828755800259641370) (lf 11610988677)) (node (lf 7449485359) (lf 837769590141796404) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 1130511268005314572) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 738665112659066888) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 139646433034251) (lf 7010555471708161441828) (lf 6715326495144419672198)) (node (lf 136901614297241) (lf 100062672257078) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401323098144) (lf 1130493677161185312) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211569) (lf 828743704692031500) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 1144050653250650123) (lf 108864000032838) (lf 2214846491)) (node (lf 104466222547104) (lf 116554675683400) (lf 104466222547104) (lf 104466222547104)) (node (lf 61030076801067) (lf 1130507971886301232) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539297) (lf 828744804740546580) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630585349) (lf 1116976279800709144) (lf 6272631657866327261206) (lf 4630585349)) (node (lf 7046733833) (lf 7822239236948668891180) (lf 7046733833) (lf 7046733833)) (node (lf 14698586323) (lf 138002266234954) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7969660047360073564168) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 7969903251635556663322) (lf 3288473613)) (node (lf 16040583343) (lf 116553870278708) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1130496974890811412) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7305676339897124077576) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 1144030862645379156) (lf 828755801064947750) (lf 119307280507029)) (node (lf 102816351084699) (lf 1026920777310273590) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280612) (lf 1130494776941264932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 6493947545257412608012) (lf 3506491) (lf 3506491))) (node (node (lf 14966579355) (lf 1026904284635496472) (lf 891820485338775620) (lf 14966579355)) (node (lf 1613893) (lf 139646433230920) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 138002266783818) (lf 69826438324303) (lf 69826438324303)) (node (lf 3211631) (lf 6272613642368306118676) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221798021) (lf 94564442800139) (lf 8191210135125922136086) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 954857684640268332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311307530437) (lf 1130494775062216712) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 6051225685288554807304) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 981886982677020730) (lf 7453277327278972731424) (lf 12013756563)) (node (lf 12282388643) (lf 1026940568519524404) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 1130491477466808342) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 101164197412872) (lf 3408153) (lf 3408153))) (node (node (lf 119309428007049) (lf 125353386082400) (lf 882796793409601574) (lf 119309428007049)) (node (lf 11732412989545260630046) (lf 102261024423994) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 65427854647335) (lf 90168208719908) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 720652913172807692) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 8486340027006813945880) (lf 8781650089261079969866) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 9371927890719907987540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 1130512371275055172) (lf 974899) (lf 974899)) (node (lf 3539321) (lf 738671709728833556) (lf 3539321) (lf 3539321)))) (node (node (node (lf 83572078723204) (lf 9328721972) (lf 7305631313796454940698) (lf 83572078723204)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967054487) (lf 134699302060040) (lf 14967054487) (lf 14967054487)) (node (lf 69826438225983) (lf 7231844327605877866504) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 116557292929096) (lf 909815092638990368) (lf 954846693886673028)) (node (lf 101717107957927) (lf 136347495776308) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1130493676758532122) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8781541966586139164680) (lf 3227943) (lf 3227943))) (node (node (lf 120409073868947) (lf 1117018060974129252) (lf 909820590197129258) (lf 120409073868947)) (node (lf 140200551866543) (lf 9371927876426256826426) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 137999850209318) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342681) (lf 7453277316283856453644) (lf 3342681) (lf 3342681))) (node (node (lf 6778363941) (lf 9150539907251877609496) (lf 6778363941) (lf 6778363941)) (node (lf 12101532535098123517960) (lf 1035947767908532314) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603)) (node (lf 83571943604235) (lf 891813891221798932) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 548869) (lf 83572212269080) (lf 7453340371076686266388) (lf 548869)) (node (lf 94569074278532) (lf 9371927857734559154200) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094792527882) (lf 9150612001129799385178) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859763) (lf 134706147213416) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 119856096297012) (lf 6272631660065350516762) (lf 221195)) (node (lf 103915728511117) (lf 1026915279752134700) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161600663) (lf 1130485979237498892) (lf 14161600663) (lf 14161600663)) (node (lf 140203773386943) (lf 720650714149552136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256524826167014998022) (lf 9328918600) (lf 828753601907441700) (lf 10256524826167014998022)) (node (lf 135802102669479) (lf 8043618185729653817398) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424664121374) (lf 1130500273828397082) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 8191327221019652587528) (lf 3162411) (lf 3162411))) (node (node (lf 8043618172539877081226) (lf 1117019159478976519) (lf 882802290967740464) (lf 8043618172539877081226)) (node (lf 12819341489) (lf 1144016568389992506) (lf 12819341489) (lf 12819341489)) (node (lf 7047274569) (lf 1130507971483648042) (lf 7047274569) (lf 7047274569)) (node (lf 3490139) (lf 972878683977744396) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 83569326358539) (lf 7010456384819777716246) (lf 1204363)) (node (lf 1035927981061849222) (lf 94562832252972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 630578721601978376) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 837769590141796363) (lf 7453277323980437848090) (lf 647199)) (node (lf 7449468967) (lf 1026920777309929524) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 134699570495500) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 7231871349203642138632) (lf 3416479) (lf 3416479))) (node (node (lf 18143619768329) (lf 116557561462868) (lf 882806693040783396) (lf 18143619768329)) (node (lf 34638576115739) (lf 8412670160794827784246) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504023779) (lf 134702523744288) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7969660049559096819724) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 7822194189957278826520) (lf 118759604682840) (lf 4228112411)) (node (lf 5033730115) (lf 1144030862041055304) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261412394) (lf 1130514568956166192) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506533) (lf 6125012668180596998164) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 819749693805658123) (lf 8191102048734865047574) (lf 4630683653)) (node (lf 1333122667527847944) (lf 819749697295401004) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1728659) (lf 1103463281693196296) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 6124994647185017716744) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1543675923) (lf 100062672109579) (lf 6272631663363885400096) (lf 1543675923)) (node (lf 11879702701) (lf 7114129460) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7231916385199915925512) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 1026940568519524363) (lf 792724800862027814) (lf 119307280507017)) (node (lf 9224227823600260169882) (lf 8486529194683838267446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134155788370116) (lf 101166076616740) (lf 134155788370116) (lf 134155788370116)) (node (lf 3277119) (lf 7453178237092054122508) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 999906876395864132) (lf 1318945)) (node (lf 14295802051) (lf 126450951569480) (lf 14295802051) (lf 14295802051)) (node (lf 17114718439) (lf 138004682702958) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 7305631310497920057364) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 94565113888779) (lf 7969903249436533407766) (lf 581639)) (node (lf 1417261) (lf 94565114118188) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 138001058430984) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 7010456377123196321800) (lf 893021) (lf 893021))) (node (node (lf 3556974613) (lf 1035930178205564986) (lf 909828290536620064) (lf 3556974613)) (node (lf 1387172460461703188) (lf 125351037239348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956382669815962) (lf 1130500273559961622) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 8191210127429340741640) (lf 3244315) (lf 3244315))) (node (node (lf 7969822190145161576584) (lf 9329000544) (lf 8191264187117543702566) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 1144016568389795898) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 101166210785318) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260747) (lf 6272640659568023879692) (lf 3260747) (lf 3260747))) (node (node (lf 15235063971) (lf 83569326751768) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 1144030862041153620) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 134703328591940) (lf 811059) (lf 811059)) (node (lf 3416479) (lf 7453232284685629177876) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 837753102634795032) (lf 882786897804951572) (lf 548883)) (node (lf 1026915284114751620) (lf 1116976278525444120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 9371981937213971415130) (lf 119860392116362) (lf 119860392116362)) (node (lf 958565) (lf 5682227753418909384712) (lf 958565) (lf 958565))) (node (node (lf 1269899) (lf 125351036878859) (lf 7453223280784909303834) (lf 1269899)) (node (lf 846773498580123788) (lf 1026915280154820652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 999917878626533526) (lf 1130493675819008012) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1148555359906676926) (lf 6493992579054663139336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10256632915856606773254) (lf 126450682888203) (lf 747687705076613156) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 837769593363054646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612319) (lf 1130512368456482842) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867))) (node (node (lf 6241345549) (lf 1144040757645852683) (lf 909831590682116158) (lf 6241345549)) (node (lf 12819243169) (lf 1035930175990972474) (lf 12819243169) (lf 12819243169)) (node (lf 8121032777) (lf 1130522265135022122) (lf 8121032777) (lf 8121032777)) (node (lf 3277151) (lf 882782499758440460) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 6493974572352735019030) (lf 1597587)) (node (lf 2617548809) (lf 1026915279751774252) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 1117019159479009382) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 6051198663690790535176) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 954863185621057590) (lf 972878684917268506) (lf 1433739)) (node (lf 12819243183) (lf 1144014369366392884) (lf 12819243183) (lf 12819243183)) (node (lf 12691792317210304249880) (lf 1103466581033435156) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 8191102041038283653128) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 1035944469373550603) (lf 7453340379872779288612) (lf 48929945329673)) (node (lf 11585104751532957843482) (lf 9371900852629469298742) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007331) (lf 1130512368859136032) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 5682272791614206427148) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 9150359763266782461976) (lf 7453376422963449479230) (lf 6375858207)) (node (lf 14161584323) (lf 119853881704520) (lf 14161584323) (lf 14161584323)) (node (lf 7315742765) (lf 134701986414640) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 7231817312605183361044) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 837764098019508268) (lf 7453277321781414592534) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 7822257251347178405932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 1130488177992351752) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 7231799291609604079624) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422773267) (lf 1116992772475125814) (lf 6494001599448057430048) (lf 3422773267)) (node (lf 1466419) (lf 116554675683380) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1130514567077117972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 8191147077034557440008) (lf 3195157) (lf 3195157))) (node (node (lf 119307817394325) (lf 119853881704459) (lf 909828290939273254) (lf 119307817394325)) (node (lf 1564735) (lf 1035927976967716918) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 6272613637970259607564) (lf 3178821) (lf 3178821))) (node (node (lf 10625756950164884619280) (lf 8412535036313332006936) (lf 8781560015069509140550) (lf 10625756950164884619280)) (node (lf 14295801989) (lf 139646433312840) (lf 14295801989) (lf 14295801989)) (node (lf 1958065) (lf 1130514569895690302) (lf 1958065) (lf 1958065)) (node (lf 3252619) (lf 720657311219318804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1144008872681259052) (lf 972859989864153110) (lf 1630343)) (node (lf 59926403964965) (lf 954857685445673004) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 1103490769484300296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 693629116385280008) (lf 2007261) (lf 2007261))) (node (node (lf 5704687637) (lf 102263910383674) (lf 7453340377673756033056) (lf 5704687637)) (node (lf 34638307680295) (lf 139646433230900) (lf 34638307680295) (lf 34638307680295)) (node (lf 761947) (lf 1130514567211335702) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 7969876220142187741192) (lf 3391773) (lf 3391773))) (node (node (lf 6107127827) (lf 139647037456480) (lf 7453277332776530870314) (lf 6107127827)) (node (lf 12819292319) (lf 954865382698156090) (lf 12819292319) (lf 12819292319)) (node (lf 135805189808295) (lf 1130507971215212582) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 7453232280287582666764) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 1116976278525247512) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 9371972926716181774420) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437)) (node (lf 3539325) (lf 7969759133148945661972) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 83572212432920) (lf 909808495569223700) (lf 1138821)) (node (lf 3691307043) (lf 9371972893730832941080) (lf 3691307043) (lf 3691307043)) (node (lf 13624713357) (lf 1035953265466703968) (lf 13624713357) (lf 13624713357)) (node (lf 2007269) (lf 6272523563778688778248) (lf 2007269) (lf 2007269))) (node (node (lf 24740152582149) (lf 126453166161972) (lf 7305658335394219212826) (lf 24740152582149)) (node (lf 3288719403) (lf 1116987273641803820) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568218308758) (lf 134702523580428) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195139) (lf 7453223270889304653832) (lf 3195139) (lf 3195139))) (node (node (lf 12282175639) (lf 136348502523976) (lf 7453250307880231714852) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 100062001168438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348696) (lf 137999044902938) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325))) (node (node (lf 1279072873453092876) (lf 139647037456490) (lf 107764488405060) (lf 1279072873453092876)) (node (lf 12416589985) (lf 1144016568390074426) (lf 12416589985) (lf 12416589985)) (node (lf 59930565173291) (lf 1130534359763107882) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440993) (lf 5903633724897170210836) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 83572212711448) (lf 7453205264187376533526) (lf 872488965)) (node (lf 7046750217) (lf 1144008871808237612) (lf 7046750217) (lf 7046750217)) (node (lf 6107586627) (lf 137999447662624) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 7231790284410349322248) (lf 2023655) (lf 2023655))) (node (node (lf 95668115947654) (lf 981884783653765174) (lf 7969849208440028119066) (lf 95668115947654)) (node (lf 16040452267) (lf 102261024309300) (lf 16040452267) (lf 16040452267)) (node (lf 16711884953) (lf 738671711003901972) (lf 16711884953) (lf 16711884953)) (node (lf 3260681) (lf 828755799051681800) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929301) (lf 1117009264881107028) (lf 909817291662245924) (lf 88520954929301)) (node (lf 103916399583387) (lf 981884781439172662) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 134700912672800) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 6051225687487578062860) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 954846689523826712) (lf 972881980096708670) (lf 14966595743)) (node (lf 15235342531) (lf 126450683084872) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 134703329247300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 8781343814799604269076) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 954857684640038923) (lf 972878684648833046) (lf 13221601413)) (node (lf 102816082665643) (lf 837764095804915756) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974708232082422267924) (lf 1103472077786349576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040507) (lf 8191029983444245594120) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 954865384912748602) (lf 747685506053357600) (lf 12013707411)) (node (lf 3557187603) (lf 1117009263874179124) (lf 3557187603) (lf 3557187603)) (node (lf 121510733373595) (lf 137998642249748) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 891813890416492552) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349897) (lf 1144034160575987719) (lf 1071957877524906022) (lf 101715631349897)) (node (lf 69823216705583) (lf 1144014369366818870) (lf 69823216705583) (lf 69823216705583)) (node (lf 56631493189671) (lf 1103500666968145956) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 7305631306099873546252) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 8043618169236979400728) (lf 8191327257303536304202) (lf 2617548835)) (node (lf 1630279) (lf 8486484175180238897236) (lf 1630279) (lf 1630279)) (node (lf 1007735) (lf 138001460822078) (lf 1007735) (lf 1007735)) (node (lf 3449251) (lf 6493992585651732906004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899151881) (lf 102258474123275) (lf 828750302701420570) (lf 4899151881)) (node (lf 11068532859376786292772) (lf 9150539918246993887276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564352151) (lf 1103500665089097736) (lf 14564352151) (lf 14564352151)) (node (lf 2089087) (lf 6493974564656153624584) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 1144016568994218042) (lf 7969885240535582031904) (lf 83572884127876)) (node (lf 65425170161687) (lf 126450951569460) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832853205) (lf 1130534358420930582) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 7969885227341442498568) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776339) (lf 1035953265466703883) (lf 7453340383171314171946) (lf 102815008776339)) (node (lf 105015911309487) (lf 8486484160886587736122) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108012517094375590) (lf 1130522264866586662) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539285) (lf 7969759128750899150860) (lf 3539285) (lf 3539285))) (node (node (lf 3557072931) (lf 8412670144302153367576) (lf 3557072931) (lf 3557072931)) (node (lf 48933166948361) (lf 1144030862041235540) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 1130522267282505802) (lf 2056439) (lf 2056439)) (node (lf 3441023) (lf 792714905257377812) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 981868290710913048) (lf 1071938082557460500) (lf 1138823)) (node (lf 127005875298467) (lf 1143997876692402200) (lf 127005875298467) (lf 127005875298467)) (node (lf 1810573) (lf 1117019159478976608) (lf 1810573) (lf 1810573)) (node (lf 8121147495) (lf 7305541231908302716936) (lf 8121147495) (lf 8121147495))) (node (node (lf 94567463469188) (lf 136347495333899) (lf 7453250302382673575962) (lf 94567463469188)) (node (lf 3154468903) (lf 100060390408244) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 1103490769752735756) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 6272640657369000624136) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 139647305891912) (lf 7305703376888051138596) (lf 1253401)) (node (lf 16711622809) (lf 1116992771199664182) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 1130494776672829472) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 1144050654123114616) (lf 1071965575314260038) (lf 2214846487)) (node (lf 104465954111648) (lf 1026937269984591944) (lf 104465954111648) (lf 104465954111648)) (node (lf 61030076604459) (lf 1103489672657010736) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 7453160227091591118868) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 1143997877296545816) (lf 7453223278585886048278) (lf 1409392645)) (node (lf 7046832137) (lf 8043600165833586163756) (lf 7046832137) (lf 7046832137)) (node (lf 14295916739) (lf 138003608412254) (lf 14295916739) (lf 14295916739)) (node (lf 66528440295513) (lf 8191020976244990836744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214731785) (lf 1035927976698888203) (lf 8191264180520473935898) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 119852807815220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52233044189211) (lf 1103478675661520916) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 7453250292487068925960) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929289) (lf 1144030862041055243) (lf 7453250308979743342630) (lf 88520954929289)) (node (lf 9224227824150620029098) (lf 1035927976699232310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678058756990325784612) (lf 1103475378200330276) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 828747003226963980) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 1035911484024455192) (lf 7969903274725300846660) (lf 12819095703)) (node (lf 55531042054213) (lf 1035953265466703944) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291535) (lf 134704671424600) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 6493974571253223391252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 94567328907308) (lf 7305793441184017317910) (lf 1105927)) (node (lf 783720904639398026) (lf 981879282807144492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 117112149942421) (lf 1130496974085505032) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 6125012661583527231496) (lf 2089211) (lf 2089211))) (node (node (lf 14161240211) (lf 102263910301754) (lf 792721502327144480) (lf 14161240211)) (node (lf 12282388627) (lf 1035947767908483124) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 1103472078725873686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 1071957875511640072) (lf 3424537) (lf 3424537))) (node (node (lf 6789122479188201341064) (lf 126452897726560) (lf 7453376409769309945894) (lf 6789122479188201341064)) (node (lf 11732696719070832476190) (lf 1026922976333332538) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 108203214782563847118798918) (lf 137999715991588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408201) (lf 6272631652368769122316) (lf 3408201) (lf 3408201))) (node (node (lf 3422904355) (lf 837753100688637976) (lf 999917871512141912) (lf 3422904355)) (node (lf 12027736542807803314182) (lf 1026937269984690260) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1007715) (lf 1130514570298343492) (lf 1007715) (lf 1007715)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9195012228) (lf 116557292929076) (lf 7453205266386399789082) (lf 9195012228)) (node (lf 103915460059301) (lf 8486484153190006341676) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577667271) (lf 137997836943368) (lf 16577667271) (lf 16577667271)) (node (lf 14093884496544902529118) (lf 7305631303900850290696) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558232961156) (lf 116557561364552) (lf 8781559994178788212768) (lf 116558232961156)) (node (lf 101717107957911) (lf 139646433312820) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701915) (lf 1130494776270176282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 7969903241739952013320) (lf 3260711) (lf 3260711))) (node (node (lf 837756402512576650) (lf 1117018059967332363) (lf 972870984980430890) (lf 837756402512576650)) (node (lf 140200551833775) (lf 1026922976333529146) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273498697) (lf 1103512761730449446) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 792710507210866700) (lf 3359067) (lf 3359067))) (node (node (lf 6778429477) (lf 9371900836136794882072) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 119853881753690) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 134704670769240) (lf 2056419) (lf 2056419)) (node (lf 116557561364487) (lf 909828289731313684) (lf 116557561364487) (lf 116557561364487)))))) (node (node (node (node (node (lf 155659) (lf 819738704125280280) (lf 7969849205141493235732) (lf 155659)) (node (lf 125355869642914) (lf 1026904284635856920) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328519692063694858) (lf 9371972930014716657754) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1728691) (lf 138004682096744) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 9060483124) (lf 6493992588950267789338) (lf 352267)) (node (lf 103915460010125) (lf 94565114314796) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716423) (lf 1103466580496564236) (lf 16577716423) (lf 16577716423)) (node (lf 1148555360443678942) (lf 8781370829800298774536) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10256632915856673923090) (lf 125353386082376) (lf 7010510435711887654948) (lf 10256632915856673923090)) (node (lf 105015642841255) (lf 837769592691966006) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382577569822) (lf 138001058578458) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 972852293282758664) (lf 3195179) (lf 3195179))) (node (node (lf 2214813717) (lf 1117019160485757030) (lf 7969885249331675054128) (lf 2214813717)) (node (lf 12819341473) (lf 1026922976736215098) (lf 12819341473) (lf 12819341473)) (node (lf 66527500738633) (lf 1130511270018580522) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 101164465848332) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 83572212629528) (lf 7453178242589612261398) (lf 1335435)) (node (lf 1035927981531652230) (lf 954857684640104492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1117018059967381604) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 5534689829625983565832) (lf 17114800375) (lf 17114800375))) (node (node (lf 647215) (lf 837769595577647158) (lf 855785094605422618) (lf 647215)) (node (lf 7449600047) (lf 1035927976698888244) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 137998105378828) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 1026937269984591883) (lf 909828290805055524) (lf 48930482233367)) (node (lf 34638576050203) (lf 8486457137089800208438) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 138001058627616) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 8191020978444014092300) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 8043555118842196099096) (lf 130854232637544) (lf 6375596059)) (node (lf 5033746499) (lf 119853210615880) (lf 5033746499) (lf 5033746499)) (node (lf 109412288167125515646877738) (lf 1103500667773452336) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 6272586620770541846548) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 819749699509993516) (lf 747680008495218710) (lf 4630814725)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1130484879457419272) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 6272568599774962565128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111379) (lf 100064887128118) (lf 7453223284083444187168) (lf 1812111379)) (node (lf 11879702701) (lf 136347495497780) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 1103489670777962516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 7305703361494888349704) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007063) (lf 1035947770123173978) (lf 855785095410728998) (lf 119309428007063)) (node (lf 1548475) (lf 1026920777712959542) (lf 1548475) (lf 1548475)) (node (lf 134155788370084) (lf 138001058660388) (lf 134155788370084) (lf 134155788370084)) (node (lf 3309887) (lf 7969687071156861091852) (lf 3309887) (lf 3309887))) (node (node (lf 2214797329) (lf 819738699897421848) (lf 1071964470836527172) (lf 2214797329)) (node (lf 15369543875) (lf 1117019159478976584) (lf 15369543875) (lf 15369543875)) (node (lf 16040911023) (lf 1130511271360757822) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 7453205263087864905748) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 94567328989228) (lf 8191264178321450680342) (lf 1122439)) (node (lf 26941055131685) (lf 1116987273641525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 1130507969201946632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 7305604282303086018568) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5704458261) (lf 102261695397895) (lf 972878685319921696) (lf 5704458261)) (node (lf 11363716796102272647188) (lf 126450683084852) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 138001058545686) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 8781505937789120135176) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161560200) (lf 136348502524000) (lf 909818391173873702) (lf 7969822190145161560200)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 135805726941383) (lf 134702523793446) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293515) (lf 6494001588452941152268) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 1026904284635660312) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 8486529211176512684116) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 138001863475268) (lf 679987) (lf 679987)) (node (lf 3441021) (lf 8191102047635353419796) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 837753097467133963) (lf 8191246162823429537812) (lf 548899)) (node (lf 125355869642884) (lf 1143997876692320280) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663173) (lf 1117012562409242714) (lf 1663173) (lf 1663173)) (node (lf 958549) (lf 5903588682303826657288) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 125353654517812) (lf 6272640667264605274138) (lf 1400971)) (node (lf 846771849111306380) (lf 9150611975841031946284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1108007568621060246) (lf 1130494775330652172) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9408965512754617893054) (lf 828752500516749320) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893331) (lf 126453166161992) (lf 6494019616045590200356) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 9371783759039157452854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587295) (lf 1130514567479771162) (lf 17114587295) (lf 17114587295)) (node (lf 3326251) (lf 5682263784414951669772) (lf 3326251) (lf 3326251))) (node (node (lf 2214764557) (lf 1144040758518464614) (lf 972881985465417790) (lf 2214764557)) (node (lf 12685090993) (lf 9150620990736868098106) (lf 12685090993) (lf 12685090993)) (node (lf 61030211084363) (lf 1130525563669954602) (lf 61030211084363) (lf 61030211084363)) (node (lf 3318163) (lf 909804097522712588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 1035911484024225803) (lf 828750302432985110) (lf 1597603)) (node (lf 7046750245) (lf 1035922479140732972) (lf 7046750245) (lf 7046750245)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 6124985639985762959368) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302663) (lf 954863182198259723) (lf 101165405372442) (lf 1302663)) (node (lf 16040468655) (lf 102259413696564) (lf 16040468655) (lf 16040468655)) (node (lf 12691900403601361141784) (lf 1130488178797658132) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178761) (lf 747672311913824264) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 116557293109332) (lf 855774096133701668) (lf 48930482233353)) (node (lf 11585104749883086422042) (lf 981884780768084022) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1035953273856082082) (lf 1130514567882424352) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424567) (lf 7453160222693544607756) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 819738698689445912) (lf 7969903271426765963326) (lf 10805829787)) (node (lf 15235326147) (lf 1117012562409111624) (lf 15235326147) (lf 15235326147)) (node (lf 7315693613) (lf 138000521297968) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7305604288900155785236) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 94562832187399) (lf 882806692101259286) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 8043618180232095678508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 720650715021967368) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521802424) (lf 7305586267904576503816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570256915) (lf 102263910105146) (lf 828753601639006240) (lf 5570256915)) (node (lf 3691421747) (lf 1026937269984591924) (lf 3691421747) (lf 3691421747)) (node (lf 104576584816600607743361050) (lf 1103500665894404116) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 792708308187611144) (lf 3162391) (lf 3162391))) (node (node (lf 101715094446217) (lf 119856096428122) (lf 972878685722574886) (lf 101715094446217)) (node (lf 34638576148527) (lf 9150620988537844842550) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616135) (lf 1103490771363348516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 828750301761896460) (lf 3195205) (lf 3195205))) (node (node (lf 10805829785) (lf 819738702179123224) (lf 8191327255104513048646) (lf 10805829785)) (node (lf 15369543813) (lf 1144050653250650184) (lf 15369543813) (lf 15369543813)) (node (lf 1949872) (lf 1130522266477199422) (lf 1949872) (lf 1949872)) (node (lf 3375481) (lf 8781370836397368541204) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 100064618266676) (lf 999881587628425238) (lf 1122313)) (node (lf 59926403964941) (lf 8412670155297269645356) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834291348) (lf 1130512367248523272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 6051252706886319079432) (lf 2007229) (lf 2007229))) (node (node (lf 83418980840614172431630340) (lf 1116994971229945914) (lf 7305793446681575456800) (lf 83418980840614172431630340)) (node (lf 34638307680279) (lf 125351439925300) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321749) (lf 1130525562327777302) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 882780300735184904) (lf 3440925) (lf 3440925))) (node (node (lf 6107389979) (lf 139646433230859) (lf 909828291207708714) (lf 6107389979)) (node (lf 17114325175) (lf 9150539925943575281722) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846534) (lf 1130511269750145062) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424597) (lf 747674510937079820) (lf 3424597) (lf 3424597))) (node (node (lf 15235113123) (lf 1143997876692123672) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1035944469642133588) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007267) (lf 134703462809670) (lf 2007267) (lf 2007267)) (node (lf 3359103) (lf 8191120062033862934548) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 954846692946640920) (lf 8781559987581718446100) (lf 1204357)) (node (lf 3691372583) (lf 1035911484293300248) (lf 3691372583) (lf 3691372583)) (node (lf 14832722061) (lf 125351439925344) (lf 14832722061) (lf 14832722061)) (node (lf 2007253) (lf 6493884492663606050824) (lf 2007253) (lf 2007253))) (node (node (lf 3020038157) (lf 9060565044) (lf 7453232287984164061210) (lf 3020038157)) (node (lf 3288719399) (lf 1144008871808679980) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 138001058463756) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 7969732104954111623176) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 136348770959432) (lf 765702103586127908) (lf 12282159251)) (node (lf 12416639129) (lf 1026920777310076982) (lf 12416639129) (lf 12416639129)) (node (lf 12986944728738600517664) (lf 1130534358689366042) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 6272559594774731063308) (lf 3522861) (lf 3522861))) (node (node (lf 1279072873855746060) (lf 139647305891946) (lf 909835988728627270) (lf 1279072873855746060)) (node (lf 104466222612656) (lf 9372062984415078187066) (lf 104466222612656) (lf 104466222612656)) (node (lf 59930564976683) (lf 134702523875376) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490145) (lf 6051207677487115059220) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 7969714098252183502870) (lf 1409359877)) (node (lf 3288637449) (lf 6863008545114027376684) (lf 3288637449) (lf 3288637449)) (node (lf 6107586579) (lf 138000118751274) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 7305577260705321746440) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 100064618610742) (lf 8191210137324945391642) (lf 1140957193)) (node (lf 12819226791) (lf 102261695397940) (lf 12819226791) (lf 12819226791)) (node (lf 136903762026649) (lf 1130493676355878932) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326217) (lf 7010528434717234380808) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 1117009263874179083) (lf 972867686445547556) (lf 84122774184073)) (node (lf 105015911276715) (lf 9150566945342316298294) (lf 105015911276715) (lf 105015911276715)) (node (lf 59930162274341) (lf 137999447556128) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 6125012663782550487052) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 981868287690702872) (lf 7969885260326791331908) (lf 10671579287)) (node (lf 15235375299) (lf 7114326088) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833871) (lf 134703463465030) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539307) (lf 6051252713483388846100) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074183301) (lf 954857688331354156) (lf 101165136936982) (lf 11074183301)) (node (lf 102815948431523) (lf 9150422824656682041388) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726246480931749908) (lf 1130493675550572552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007723) (lf 675614717875765256) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 981886982408585274) (lf 7453250305681208459296) (lf 14161191059)) (node (lf 3959873587) (lf 1144030862041055284) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1130534358286712852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 909828288926007304) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394313) (lf 1144034161180262490) (lf 7453340380972290916390) (lf 119307817394313)) (node (lf 69823216705567) (lf 954865381221662778) (lf 69823216705567) (lf 69823216705567)) (node (lf 65428391780423) (lf 1130525563267301412) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7453205258689818394636) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 837753100017549336) (lf 972888577166475338) (lf 2885984291)) (node (lf 56630151028807) (lf 981901274113589332) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947)) (node (lf 3473785) (lf 828752501322055700) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 102263909990452) (lf 7010483408616565243930) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 9371900847131911159852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14967054535) (lf 1130522262853320712) (lf 14967054535) (lf 14967054535)) (node (lf 69826975227967) (lf 828750301493461000) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 954846693886673028) (lf 1144016568389681163) (lf 891800694129475616) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 1117019159478976564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810651) (lf 1103469879971020826) (lf 1810651) (lf 1810651)) (node (lf 3211553) (lf 8191246156226359771144) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 1035953267949748324) (lf 7969876238833885413418) (lf 120407194820755)) (node (lf 105015911309471) (lf 981886980462428218) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108016365720617126) (lf 1130525563401519142) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178841) (lf 8191120057635816423436) (lf 3178841) (lf 3178841))) (node (node (lf 6778298403) (lf 8486457120597125791768) (lf 6778298403) (lf 6778298403)) (node (lf 57729259970569) (lf 9372062998708729348180) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 855785094202769428) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 981868287690473483) (lf 5903651740395191353366) (lf 1204359)) (node (lf 127005875364007) (lf 9372062965723380514840) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 136347495776352) (lf 14832672909) (lf 14832672909)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 136348770959412) (lf 7969759136447480545306) (lf 253969)) (node (lf 4228243499) (lf 954863182198259764) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1130512367516958732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 6494001586253917896712) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 981901276059746388) (lf 7453277329477995986980) (lf 18143619768341)) (node (lf 136351858475160) (lf 1144014369366540342) (lf 136351858475160) (lf 136351858475160)) (node (lf 6913040483) (lf 1130496975696117792) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 774702702281457688) (lf 972888582535184458) (lf 4228128799)) (node (lf 103366442483872) (lf 1035944469373550664) (lf 103366442483872) (lf 103366442483872)) (node (lf 58830516477995) (lf 1130511270421233712) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 7969669061156398088212) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 1143997877564981272) (lf 6494001593950499291158) (lf 2483134469)) (node (lf 1333122667527847972) (lf 819749696624312364) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14295916691) (lf 138004682154094) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 666607518621007880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 1035927979182309430) (lf 909811794104107034) (lf 3288473609)) (node (lf 1450033) (lf 6443040820) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 1130500273425743892) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 8191120055436793167880) (lf 3326221) (lf 3326221))) (node (node (lf 101715631349911) (lf 1144030862913814612) (lf 828759099599880230) (lf 101715631349911)) (node (lf 9224227824150620029082) (lf 100062672453686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 1130496975964553252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162431) (lf 7010456379322219577356) (lf 3162431) (lf 3162431))) (node (node (lf 14966579351) (lf 83569997676568) (lf 909834883848290372) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 125351439925320) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503516619794991923246) (lf 138003608961118) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 828750302298767380) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 882787997316579350) (lf 73735)) (node (lf 837765199746654346) (lf 94564443029548) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510599237829) (lf 1103478674856214536) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 6272586614173472079880) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 1026922976333217803) (lf 855785095008075808) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 119853881704500) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675162) (lf 1130493676490096662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 7231979435594699227144) (lf 3490073) (lf 3490073))) (node (node (lf 7969714099905612644488) (lf 126450683084811) (lf 7969885243834116915238) (lf 7969714099905612644488)) (node (lf 11732696719070564040734) (lf 1035930175722291258) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214782563847118798886) (lf 1130534359360454692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 7010501415318493364236) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 9150422813661565763608) (lf 1071975465952804952) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 1035944469373648980) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1007699) (lf 1103500669115629636) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 828753600833699860) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10201669766) (lf 116553870114827) (lf 7969714100451206758426) (lf 10201669766)) (node (lf 95119232770189) (lf 981879283881033772) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564253847) (lf 1130534357481406472) (lf 14564253847) (lf 14564253847)) (node (lf 14093884496544902529086) (lf 7453205256490795139080) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558434312324) (lf 119855827861576) (lf 972865487422292000) (lf 116558434312324)) (node (lf 105015777091751) (lf 1144050653250650164) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 765696606900404250) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 8191264170624869285896) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 1117018061242564708) (lf 909828291610361904) (lf 981871590588432522)) (node (lf 140200551833759) (lf 1035930175722487866) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274597) (lf 1130534359494672422) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 855785093665898508) (lf 3391835) (lf 3391835))) (node (node (lf 55528894341157) (lf 8412697165899917639704) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1117012562409160794) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 134705073422430) (lf 2056403) (lf 2056403)) (node (lf 774702707851493400) (lf 972878684514615316) (lf 774702707851493400) (lf 774702707851493400)))))) (node (node (node (node (node (lf 548875) (lf 819738698689216523) (lf 8191210134026410508308) (lf 548875)) (node (lf 1026915284114751620) (lf 1035911484024815640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1035947768177016922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 5460866824533992112136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 9328918580) (lf 828752501724708890) (lf 614411)) (node (lf 846773498580123812) (lf 1116987273641721900) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966907031) (lf 1130488178260787212) (lf 14966907031) (lf 14966907031)) (node (lf 1148555360443678910) (lf 6125057697579801018376) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10256632912558071889926) (lf 125353654517832) (lf 7453232293481722200100) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587355) (lf 1130507970409906202) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 999873891047030792) (lf 3244331) (lf 3244331))) (node (node (lf 2214813709) (lf 1117019159478976523) (lf 891809490222497840) (lf 2214813709)) (node (lf 12819308721) (lf 9150611983537613340730) (lf 12819308721) (lf 12819308721)) (node (lf 8121032805) (lf 1130512369530224682) (lf 8121032805) (lf 8121032805)) (node (lf 3211615) (lf 7453340366678639755276) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 1026904286984699928) (lf 8191048005539336503318) (lf 1597579)) (node (lf 8486322024707295297670) (lf 981879282806980652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1144039658134257764) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 5682263782215928414216) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 100064618414134) (lf 891813891624452122) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 100062672109620) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 1130534357749841932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 7453232278088559411208) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 1026937272601968724) (lf 972878685588357156) (lf 48929945346057)) (node (lf 11585104751532957909034) (lf 954863183674900534) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789603) (lf 1130507970812559392) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 666609717644263436) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 774702705234247704) (lf 7969876249829001691198) (lf 4228112407)) (node (lf 13356277955) (lf 1026940568519524424) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176132714901618730) (lf 1130522265537675312) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359079) (lf 828747003763834900) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 837764092583575559) (lf 828755799991205910) (lf 9463472261)) (node (lf 58827831877675) (lf 9371765739143089799212) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 136905708437720) (lf 6493929528659879837704) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 738678306798600224) (lf 1812127763)) (node (lf 1450159) (lf 139646433034292) (lf 1450159) (lf 1450159)) (node (lf 104576584825608357357961290) (lf 1103490770289606676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 7453277314084833198088) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 1035947767908483083) (lf 882806693175001126) (lf 88520954912905)) (node (lf 12685107373) (lf 9150611981338590085174) (lf 12685107373) (lf 12685107373)) (node (lf 1099004218327990436) (lf 1130507971080994852) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 693631315408535564) (lf 3350935) (lf 3350935))) (node (node (lf 6509830169) (lf 7822239225953552613400) (lf 7969903275824812474438) (lf 6509830169)) (node (lf 125908377182403) (lf 1144040757645852744) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718383) (lf 1130512370872401982) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 7969714097152671875092) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 1116987273641295883) (lf 909809595080851478) (lf 1237127)) (node (lf 26941055131661) (lf 1144008871808401452) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 1103489669972656136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 7453178234893030866952) (lf 2056413) (lf 2056413))) (node (node (lf 46732801155093) (lf 102263641948218) (lf 101165808025632) (lf 46732801155093)) (node (lf 1387172460461588500) (lf 7114326068) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321755) (lf 1130507970141470742) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 7305793433487435923464) (lf 3326235) (lf 3326235))) (node (node (lf 1269787) (lf 136347495694347) (lf 8781559997477323096102) (lf 1269787)) (node (lf 17114325179) (lf 954865382027067450) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941351) (lf 101166210834470) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 1035911484024619032) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1026937270387376212) (lf 57729259987013) (lf 57729259987013)) (node (lf 111830139851395718072385586) (lf 1130534361507938372) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473789) (lf 747678908983590932) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753102903230488) (lf 891794097059708948) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1026904285038542872) (lf 1368103) (lf 1368103)) (node (lf 1810635) (lf 1144034160576118874) (lf 1810635) (lf 1810635)) (node (lf 958517) (lf 6051162634893771505672) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 126452897726516) (lf 6494001596149522546714) (lf 1663115)) (node (lf 846773498580074636) (lf 9371972904725949218860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108004269683425430) (lf 1130496974353940492) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3162371) (lf 7010501413119470108680) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 9060565064) (lf 828755800930730020) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 954863182198407222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943790238) (lf 1130522264061280282) (lf 139652943790238) (lf 139652943790238)) (node (lf 3391789) (lf 5903624713299868942348) (lf 3391789) (lf 3391789))) (node (node (lf 1279072873855795220) (lf 136347495776267) (lf 104465953521726) (lf 1279072873855795220)) (node (lf 12685090977) (lf 9371981919621785370682) (lf 12685090977) (lf 12685090977)) (node (lf 61030211084331) (lf 134701583761450) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375457) (lf 972854492306014220) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 83571944275992) (lf 7231844335302459260950) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 94565113954348) (lf 3288653833) (lf 3288653833)) (node (lf 6107603027) (lf 1144050653250650218) (lf 6107603027) (lf 6107603027)) (node (lf 2089207) (lf 6493920521460625080328) (lf 2089207) (lf 2089207))) (node (node (lf 1433735) (lf 954863185889493046) (lf 1071957876719599642) (lf 1433735)) (node (lf 11745452199) (lf 954865381221548084) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 1130491477332590612) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 8781397851398063046664) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454868) (lf 116555346771979) (lf 882795693897973796) (lf 10330573015638421454868)) (node (lf 105016045559963) (lf 8412697182392592056374) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 1130522264463933472) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 675616916899020812) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 837753097467363352) (lf 8191264200311683235902) (lf 10805829783)) (node (lf 13624729795) (lf 1144034160575987784) (lf 13624729795) (lf 13624729795)) (node (lf 1639370194860933164) (lf 1130534360165761072) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391851) (lf 7453178241490100633620) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 94567060275244) (lf 891813891356016662) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 837764095133827116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 720650715424620552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905573990584) (lf 7453160220494521352200) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10134659219) (lf 954865384644313146) (lf 7305658338692754096160) (lf 10134659219)) (node (lf 3959857203) (lf 1035944469373550644) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 1130525562193559572) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 855785093397463048) (lf 3211543) (lf 3211543))) (node (node (lf 119307280490633) (lf 1117012562409111563) (lf 999900283486847014) (lf 119307280490633)) (node (lf 34638576148511) (lf 9371981917422762115126) (lf 34638576148511) (lf 34638576148511)) (node (lf 61029942616103) (lf 1130512369127571492) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 7010483400919983849484) (lf 3162439) (lf 3162439))) (node (node (lf 10805821592) (lf 837753098406936600) (lf 972886378143219782) (lf 10805821592)) (node (lf 125908377182341) (lf 981901273442500692) (lf 125908377182341) (lf 125908377182341)) (node (lf 958563) (lf 1130525565012131902) (lf 958563) (lf 958563)) (node (lf 3408249) (lf 6125057704176870785044) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1677860873) (lf 100059182432267) (lf 6125039693076896153626) (lf 1677860873)) (node (lf 26941055082509) (lf 8486457131592242069548) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054547) (lf 1103492968507588616) (lf 14967054547) (lf 14967054547)) (node (lf 1810621) (lf 6125039683181291503624) (lf 1810621) (lf 1810621))) (node (node (lf 117108257235091) (lf 1116994970222805003) (lf 882793494874718240) (lf 117108257235091)) (node (lf 34638307581975) (lf 1117018059967332404) (lf 34638307581975) (lf 34638307581975)) (node (lf 794717) (lf 134700241584150) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 8781532959386884407304) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 139647305891936) (lf 972878685991010346) (lf 50031738740763)) (node (lf 17114325167) (lf 9371900854828492554298) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 1130512369261789222) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 828755799320117260) (lf 3473749) (lf 3473749))) (node (node (lf 8338730055520019054755) (lf 8043735262827291246616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 9150621005030519259220) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 138001997692998) (lf 2007251) (lf 2007251)) (node (lf 3383707) (lf 765693307493105684) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 954846689523597323) (lf 972858890352525332) (lf 1335429)) (node (lf 6912663591) (lf 9150620972045170425880) (lf 6912663591) (lf 6912663591)) (node (lf 1810629) (lf 1117018059967332448) (lf 1810629) (lf 1810629)) (node (lf 2023543) (lf 828739306377019400) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 9329000500) (lf 6494019610548032061466) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 9372062976718496792620) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 1130507969470382092) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 8191093033839028895752) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 139647037456456) (lf 828759099465662500) (lf 12282224791)) (node (lf 16711622839) (lf 1035927976699035702) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348640) (lf 1103472079396962336) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178801) (lf 6493920523659648335884) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1144050653854679160) (lf 972886383511928902) (lf 1302559)) (node (lf 104466222612640) (lf 981901273039798344) (lf 104466222612640) (lf 104466222612640)) (node (lf 61030076801099) (lf 138001058758704) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 1116976278524854283) (lf 720658410730946582) (lf 2483101701)) (node (lf 7046832165) (lf 819749695013699628) (lf 7046832165) (lf 7046832165)) (node (lf 1745107) (lf 138001460928574) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 7453151213295266594824) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 100064887046198) (lf 7453376403172240179226) (lf 2214731789)) (node (lf 16040452263) (lf 1116994970222805044) (lf 16040452263) (lf 16040452263)) (node (lf 136354006204568) (lf 1130494775867523092) (lf 136354006204568) (lf 136354006204568)) (node (lf 3178765) (lf 7231889363602151653384) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 1117009265149542484) (lf 6494019617145101828134) (lf 101715094462613)) (node (lf 105015911211163) (lf 9371927874227233570870) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 1130534359092019232) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 6272586616372495335436) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 83569326587928) (lf 8191246189211708604484) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 136347495694408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076833839) (lf 138001998348358) (lf 61030076833839) (lf 61030076833839)) (node (lf 3342701) (lf 6125039689778361270292) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 7453340372176197894166) (lf 13221666949)) (node (lf 102816082649251) (lf 9371783753541599313964) (lf 102816082649251) (lf 102816082649251)) (node (lf 102762974726248130400518164) (lf 1103473177297993736) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007707) (lf 5903651732698609958920) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 7305703374689027883040) (lf 10403111059)) (node (lf 12550856883) (lf 119853210615860) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 1130488178931875862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 972878683709308936) (lf 3326231) (lf 3326231))) (node (node (lf 119309428072601) (lf 1144034161448697946) (lf 7969876236634862157862) (lf 119309428072601)) (node (lf 69823216672815) (lf 981886979388538938) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808136231) (lf 134701181108260) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 7969714092754625363980) (lf 3293511) (lf 3293511))) (node (node (lf 3422855203) (lf 8412553050711841521688) (lf 8781623067663315697738) (lf 3422855203)) (node (lf 12027628456416746422278) (lf 9150566961834990714964) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974931) (lf 1103490773510832196) (lf 974931) (lf 974931)) (node (lf 3506553) (lf 7231862348601457147924) (lf 3506553) (lf 3506553)))) (node (node (node (lf 83572078723204) (lf 9060286516) (lf 7231844337501482516506) (lf 83572078723204)) (node (lf 97318390292645) (lf 981879283209945132) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716441) (lf 1130525561388253192) (lf 16577716441) (lf 16577716441)) (node (lf 69826975096895) (lf 7010483398720960593928) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 116558434312338) (lf 1144016569262653498) (lf 8191264183819008819232) (lf 116558434312338)) (node (lf 11437512784544503578646) (lf 1144040757645852724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810645) (lf 1130491477735243802) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 891787499989942280) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 125353654567012) (lf 882798992432857130) (lf 120409073901723)) (node (lf 140200551866551) (lf 9150566947541339553850) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 134701315325990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 7010555458514021908492) (lf 3277145) (lf 3277145))) (node (node (lf 3557138469) (lf 954846691000483864) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745161) (lf 1026940568519573594) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023635) (lf 138002266128458) (lf 2023635) (lf 2023635)) (node (lf 3539327) (lf 882806691967041556) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 981868290979348504) (lf 6051225692985136201750) (lf 1335431)) (node (lf 819750800901554310) (lf 819749693805723692) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120959836651660) (lf 139646433312864) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523800679) (lf 7969624018563054534664) (lf 8523800679) (lf 8523800679))) (node (node (lf 385041) (lf 139646432870411) (lf 8191120065332397817882) (lf 385041)) (node (lf 7449468971) (lf 981884780365135924) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 1130514566540247052) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 981901276328181844) (lf 7969786163542802956324) (lf 13745439023113)) (node (lf 1531963) (lf 8043735279319965663286) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1103478676466827296) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 6862963498122637312024) (lf 999910180299456586) (lf 6375612447)) (node (lf 1597507) (lf 116555346772040) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 1103490772168654896) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 675621314945531924) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 94561490010123) (lf 828753600967917590) (lf 4630618117)) (node (lf 10920940892388130586632) (lf 8412535047308448284716) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1794259) (lf 1103458883646619656) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 5682272789415183171592) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288604689) (lf 100062672109575) (lf 8781559990880253329434) (lf 3288604689)) (node (lf 3288702993) (lf 125351037042740) (lf 3288702993) (lf 3288702993)) (node (lf 52232909905995) (lf 134702523645972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 828759097586614280) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394327) (lf 119853210615819) (lf 7453277330577507614758) (lf 119307817394327)) (node (lf 9224227824150619963546) (lf 1116992771199860790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304034852) (lf 1130500274499485732) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211583) (lf 7231817308207136849932) (lf 3211583) (lf 3211583))) (node (node (lf 14966841503) (lf 1116976278525083672) (lf 972885278631592004) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 1117018059967332424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503584176538181550126) (lf 16443179112) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342703) (lf 7010483405318030360596) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 7453376400973216923670) (lf 188423)) (node (lf 837764100167843978) (lf 1026915279751938092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510599237781) (lf 1130500272620437512) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 6493947543058389352456) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 1026922978950807610) (lf 882806692772347936) (lf 1220629)) (node (lf 12550824083) (lf 1117012562409111604) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 1130494776001740822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522841) (lf 7453340364479616499720) (lf 3522841) (lf 3522841))) (node (node (lf 7969822190145161576596) (lf 126453166162016) (lf 891803992664358950) (lf 7969822190145161576596)) (node (lf 96114251522628260181950494) (lf 102261695512634) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143526599) (lf 1130496976098770982) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 7453223273088327909388) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 9371783742546483036184) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 116555346870356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007667) (lf 1130525565414785092) (lf 1007667) (lf 1007667)) (node (lf 3375485) (lf 7010510426915794632724) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 116557561364532) (lf 720660609754202138) (lf 1138699)) (node (lf 103915728511141) (lf 9150566939844758159404) (lf 103915728511141) (lf 103915728511141)) (node (lf 16577667223) (lf 1103463281961631756) (lf 16577667223) (lf 16577667223)) (node (lf 14093884496544902398014) (lf 7969714090555602108424) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 119856096297032) (lf 6272640672762163413028) (lf 1237015)) (node (lf 105015777091735) (lf 837769591081353270) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451407) (lf 1130496975293464602) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 909801898499457032) (lf 3408169) (lf 3408169))) (node (node (lf 981886983952621706) (lf 126450951569419) (lf 101166881767472) (lf 981886983952621706)) (node (lf 9371806279240076607646) (lf 102261695709242) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66527500755017) (lf 1130500274902138922) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 891813890684928012) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565667) (lf 981868288764755992) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 1144034160576036954) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 138003608305758) (lf 2056371) (lf 2056371)) (node (lf 774702701744422923) (lf 101165002719252) (lf 774702701744422923) (lf 774702701744422923)))))))
set_option maxRecDepth 524288 in
private def p41254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0434fc69f0e354c3e9878d110352335a987c1a1034a33b2985c083010a33fa977c05104054b1e96392eea60316cc51652ff81124ab297cc7db0d994bbe32d82b50cbe0dfc17e92f9008e4bba963d2ff0cd20ad40449285050e01a49418197037e06ec0db81b12602021414f930b043e0bf4963930d808e026a985c0691a7e337467c8d191aaa02fc21592df023604740918cb518aa013c03b52df80be4b7a984c11b00ed4ace05392b30d594c1e15a930580d24c0e17e821ea6030ad4034821f05fa360297fc01725f14bf63dd86e4a5f708d413286951b724b2c6384695853e021432e84250b3629f412687050d2a1b0405380bf19ee130c69852f98cd20ad4044928525ef0a1c04d52ef9a8a4b1e6cb823518c54a8601492d1005a19740df81bb0816338c66e8cd719d633b4132859b098629f26a5cd4b18aa0fa46a752858cbe4bda941c6690cbe4a0c9778089250a4a8415a92c7050e4bde0f28260a5eb075404284190822379c6fc80450746003a96dc54b07bd4a869428d5d1afa08b47025285a5de4a0c13e828100a2364c6d7808505264a840568197037e06ec0db81b11c0233cc68a8d372556017c05f80a7250a35f41178c7d00ee046c96d52a1a56e34549779283050236bc02892851afa08bc63e8dc300ca01dc909814d254234da942c069056a0774942821ea5e7068408052f1856a0c3a348c6910d9a040a977d283258e4baa976c7dd0dc14bae334865f05160a3c04682b125cd4ba614792e783be0982972c7db0e9d4b8e3ee86c0a5074a0c6e152db818e017c96d52afa55e061c0448ca6a5c319a432f865b06fe0aac1ce52d58bfe17cc0338069061e4a9a941d283070e36ba941d2c51b264a0c1328d5d04ce4b5465352df818e4b7605392db8d864b6634c92d78da2040a96ac05125a7022404d52d1836e4a32967c05101354b360678118a597053403b52bf8da61eec37d52b18d9a1f6c35646cb8fba1b2a941cdc3070e36bc95892830cbe196c1028d5d045235f496582fd06fd4ac695f92b0a5974a0c15a82ab1afa36bc11482051ab94ac632e8857036e06c495852c98fde1f0a963c3871b854b1632f820d811a0832961c08f08154b0634f86fca57f19742fe85f3037e06ec0db8e011a2a130c6fc92bda46e124a95dc1532573011c03b47af8fc61eba95ac65f0cba4ad2106c2b104b90816102801704194ade32f865d2547022c0bf5283a5064a9c95152b581ae060a959c7db0d7d4ac668a8d37255f06140c38cd5194e4ab6027809aa55719742138423255337c491b8df8a54f197c32d80ad015e0dfa951d2a305561732951d2830cbe196c1bf81b703624a8c63e8dc3070e36bc11782351afa4a9694e8d5ca5474a6403b8dc31a6e34540a692a1830a335294fc2b5253b077410f5283a50631f4032929900f54a0e94185f30bd6381432482fd046635f294dc46101f14a662fd85eb009601342a35297809a01ea94ad1e90c794a0e94184950cba196c32885fb0bd60d2c2a2854325324a5452d8a670c3219f43f683c90d56296452e878f09d213ec289529580b24a5470285fb0be60fbc6f8929724094a662fd8e050be629942c18a91252f4a142b75295a40631f2949c019005a080a948c04d24054a3e33e92898fda1aac3efc7df0cc94a0e9419288a51b197c32e928b8116060a944d2850bfa17ec2f985eb0a8615bc943d205091d47ae30c91eaa50b0bf46e1528385fe370a940c5c30d0d1cbe27b84648d531aa439746a386521cc439986ab0d461c743e6872b05c218fc93fc22d05e949869308730a4fb1854257864a83cf079c0f486068d4f11443b886410d4e1f5a92dc4ef24b549ee089830ea4f3186c2bf863ca4ef05b40c752758c324992939c7cf24e31f8c38f526f8c6e191a936d21f005d49ae310867e8e531fbc39452698a26499e3b587e30f214996329867ea4c71fb4930c7ef0e39488617187218cca4884390525f8c12190292ec4f50ce1496e0e385148f8f1f1c2f352598dda1db63e9876ca4af196c31286868dbb1a9c36e525580aa081a929c7690ef71fbc3bd46478c22191a352c6a50e5a0bda928c4c90bce1dfc3e987c6a49f197c19e833f05ba096a926c6ed24971f4c39052498732491e16380b2a48b07b4159825aa4870ac412c5241855e096a21ac42f086a1a3e1de800f0e961f6c347523f8a2648f63e887d30f2548ee19e9233011a077c158825aa4730d9c19e5237811e0ebc205523581e600a410443418cbe0d1c1a052338cbe0d0239ec7db0e7948c632d922f869219c2916c06b0c660f8a915c0652453051c03c52278eaa48963dd86d2a44719943cf92218fa61f9290fc1e103c6181a90ec14901e5486e3148646a433055c25b52178bea1804246464d8c4e193290ac1af0276073a909c0652423054c03b520f80ca055403c520d829612da327c6110c9d482e32d865f172512462f9848c891712442fb848aa41331c42618c76a40f06cc0e7520580d60e9c1f1520380ca01ea900c1b30a1d47fe03283e2a3fb019403c51fb8c3a129c32051f9898e47de332877b23eb1fbc3ef51f3856609728f8c6090c7e14e48f7c7cf0f3b1f8c3ce51ed89ce13228f5c63f0cfa47a63e691e78fde1fb28f2c0db02f9478e304858b0946190a8f0c6090c3a190221ec43b087a00ba8efc1e5055e089a31ec6090c79) (q (ReplayFast.packedGroup 6 0x4f6c08f804b18c94f2e32e865f27954f8616a865b15f6183c32883290e621fbc38e85eb0bf6196c57d82e103e207ec2a28c26a7bf196c617865d181a13ec60e53dd8cba196c50d89ff09f628229edc11d023e349c9098c64a7b313e424653d7a63a1c1a9eac5b10b994f4e32f93cc8fa31f4c3e853d18d8e029a9e7cd07256a339a9e6c1ad02fd4f2e0db817ea79333949e3d2b51a091dae3f1876aa78b183c16782e2a78719a41cc53c18816372a9dfc2611b054ef668a865d0cb6482c33c93bba40234429dcc3871a094ede16782e0a76b372c2128dd4a763022c32f93b0a76706dc1bf53b184be097401480b125194ebe0d680d103054eb60d692b6a75714749d4c57923e14ad60da92b4a74f022c9d2c65d0cbe4e8e0688180a7430b541a883288fdb1fbc3f69274a737182416783290e621fbc3e6863ea65733fc2cd8d0c9b830af49958695194a35a41188dc0a6db04ec03b532b994a0af433485ff0be6196c32f82b926560dfc1ce936d061e35a4114822f1a8a318c9cac04b271b04ec8fe5209a412312a9b6c65f0572196c995837f194a0c1c2e48669057a0e742f985fd0ad24d3e249932f8cba196c900532b994a0af40d8932ea643017c6c693210352042a652c2bd26da1a6415c939d194a0e249cd932b269e0bf466f8d1b19f64d8462c812327194d3e9b682bd0d3232949cd82b907124e749a392c52616197432d865f254e0dfc0df939519be357c9a78d7500be0a4c38d935b884e108c9ad5395843e005c0ee91fd272a31ec11a8d5aa6570ae49ce83890be6196c32f85fd265601a417e837f044a06fc9cfc56909254e7632d865f03760bfc1bf539b857a1a6415c865b0cbe06dc968837f0052005417e91fd18b2080c9ccc2351a714e5e06892d0994b0af49b6869905720e2432d938f036e06ec0df8ca50b914e5611b823b18b231549b7c1dd040532969b7814d255a32949c8818718a24e4e11d8d34a723312c9bdc23b1a253296620823b19494ab605492aca6df17cc2fe84930ad24cae68d932b19f54dae9b5936f19020614643536f831a061c656536da6de4db418d937aa71f196c32f938ea6f716c41a5865d0ca2197c114937b14fe2954518816d270b183c9c2537b8c121974328865b0cbe08a411891eb14ae2a04519816d27094db69bd838923fa0054024804b26da4b449c59391045232d408e8cdca72308a432f899f0cba2694025816d19f14e3e18a837ea717019c0dd938aa71b197432f89a502da267a9c3c065032e4e1c00a8389268e05049c5c2ff02314e1e0329386a71301949b45387a4264da49a35385859e4d5a9bdc22f26f54d1e9a38cd7033233629c1c101018e030c656538180c21b1437d80a70b760862971c0a725c61c12381c085052a018438d82c10b721c5c12687db0e054dfe3ec863ea6df0af42e64c8ba6de322c647537d80ca01f29bdc23118f54de632e8d89246e361a9bbc1d90aae08629bac7cb0df14dce05e80b918814dc6114822f18a94dbe13782671a794db600a804700924b449b5cc89195e062467b5369828201da9b3c18519714d9637b86b18f961ac29acc65d18e248dc63646998d2a1a6403381bb256a0bfc1c48cfb1a364d6408c813726554d6695a8cfb1a36033c995c185196d1a6634a932b269e197432d8cdf0d32066c0d48d1b240235d2995c65f00fe020c0428cfb1abe06dc995534f817e02f468d8c5900ca4d6234cc69519be017c941935d0532029c36186990da24d3c1c48d1aa6c70ba4989534fa69e046c091811d18b232dc9b0c06525414d3e9a7935f80be040a9aec65d084a10a49adcd71246e35ba989c05f26254d6605e80b918b24aec646534f8182031c9a7535785c2498419453558fde1cc29a9c54f0aae37ba9a8c0bd01721044620534fa5a233ea9a6c65d246e104464e534b817e02f462853498c1e0b84939863ea68f066c0d08cf699170994645522b809248aa9a2c65f0cb617fc2f981b107120c3c1bf53439ae2155c6f446b98fba1ae29a0c41119194a2632e8cfb1a1a155c91b8d0aa3eb179c33291f50f8519fe944867e8d571aac3f69264a59314e42f392c90f354cfe3ee8704a67b1afc3ed86b6a61b0224986533b884a10a46f446a18eb2029c35086c8a6731a6499bc6c3014d4cd605383d90d864cce3e58752a66301840318d6ea65f19a41ce532d874a0f7a995d28d05624ca60148260a64f19742128429264b368c91b8da0a62f166c1d284c3080d4ad604592b4a58f48dc6f54695a58e4bac96292830d2a4c5c6c053218182031c9688cfea62f4a0c96386950cd20e7498b9283258e1a5497582b5036232540349320a64701dc024804b19694c8613380b3011e21942cd8db8a63f4adc6825317a5064b1c34a8d96a543012403b4695a5d64b1415a80690cbe197432d82fd07120dfc10f80a9032e06fc0db8017005a07440ee840b25421a546908d0325f7061c648469580be4c2c98b92fb0d2a09941338c8aa5f70a6402f8d511a5a34346fa80bf08564bec96f811d19954c5e6478cff2607061c68e52a1837602a496292a119c14b1e15a8069258e07749818669262e06c41ce531ba636029a98cd319014d4c763e586d0a6371b443e586c2a6331b149128100a62b4c546315317856a022403480b2a62b08ec6e05313814e1b0c988c6990da2042a38dc0a70d8e) (ReplayFast.packedGroup 6 0x22c00a93bd031a320c140809aa77b33741168cf0996b32d495b53bb8552087a9d7c63f26ff19943e787e30fc132d6177808b1182197432f80b1196a0604014821f196e06346464cb581620bbc1a8808b0cd20d2c0e18399118217ac32e85fb0cb6197c0c08029002a087c04d8cb7050234e457d81fb01d6309c5f983c90a8d1c063e08700917f1a8c24888c1069619a432d88bf06a232d41cc8cf7256a33641778d1b252e346494ccafb03ee0b2454a4cb5932632d49d68cac996b196c24886a306a2265432e865f279a124435183511326199c2f5865b0bfa341465a937f17e64a64233537f8d4612444c983511a0a32d498f865b01ce2bea94cc4af063932d633385eb0cb617f40ab8afb08ce03ac5f948bf8cba196c32f8b531666231445f8cb5039a05fc59e84fb277532d6462865d1326197c65a93cd195932d63518491263e32d408f93c907264d5c462865d27a532d665a88c50cba197c9e68c4a996b23144c984910d46199c2f5865d0cbe17f461981cd02aa05fc2338cad154e03ac5934c339182199c2f585fd263e01dc025804d253211ac5a28aa7164e07ec0738cb4917f23144c986a3092223041a586690cba197c1cb8cf7186632bc95a8cd90c82314445f937b80ee34be00a8180917f199c2f585fd063605645a884671a5e2c9c24e8b188c83030c33486a306960e5c248865b16a60d541a988c3117e264c328806d023e2734080831b02ba1b4c5538b51092a1eec16786190c821c243e787e30e3e1ccc170832d03e607dc12649938cba197c4c9808b2745329663b834b0cb62d4c33c8d0f18f9264e351834b0cd232944c9839502920e624c9c6a3069632940a38c4b0e06335c06f84911182341418d937a9183196c4c9835111814dee61884910cb64dec5a98aa716a20b3c17187270e921f643fb8239046633e494b8cfaa6f730c424886a30cb60b541a882f305de2bec6178cfb05c64a5c3938cf90e9208e49bf41478cd2051c0a68396994b12443518ca519ae4c7c9bd9387a6c2312a9bdc1231a0a33dc1c99357a6f6340a98fc65b139a0d4450d52a1815a4a82652c6a3069619a403380cf023206bc0de83991a2232942e58d14994b33dc32d86791436071c60f47038cd204dc0998396892312443818cd70cba196c6528d11037a143a652c65d0cbe2dd4652920a9a1f19a4398c5cb07311c0e248865f11d61a8c1a586690cba4ad40bf8181035a0054068839919b232a40c68c830592026a248c65f16161a8c07f82ef0e624c7c55a87030cbe239c475865d0bfa05fc0c080b1037200a410f8cb701d62dac25884908e0719a4351834b0e624c7c32f88eb16164d5c3818399156a0bbc47386670bd617f467d8cad252e33e407581fb16d62e141e4846a8e07197c18d8b9111d6199c2f5865d0bfa07340ab817f16fe119c3818d0ea6af19a432e865f1a0a4f341cb531f8e62197c35188eb069619a432e931f17220c6c68293af072d4c7e39886a30cbe2c2c17782ed2416188447388eb069619a432e860926ae4e1c5b580ef263e06043938d0519f61d240a681490fb2312c1cc87f7252e08e467c53878cbe12645bf53578c1219043e787e30e3e4c7e06f865f05c62ad2353c609085e128427486a6a52f0aa494e5285a47a1452398c65f1616276c35182ef11ce0d2c39892851a0a32b467d929707264ef468182b726c2087c62581dd253f08d467c529799ee048c03e8c4aa50b197c475865d27461cc432f89db11ce19a465b9285073232bc1548123043e311400b807aa50b197c475865d27991cc632f8ab513b6239c33385eb0bfa037c08f80e716d6119c23584af063a4a5c63146a38d461cc4683865d0cbe23ac0bf865d0cbe2dd490581b91b9e329627d8b7e8e63197c3518ab511d6239c39893cb0cbe199c2f585fd195a038c07589db16d630de25884668e6319a49cb8d05070e340c3988cf903ee08a46528cfb050e0ad49424731a72e0e1c681929f00aa33ec11792cb18951c0e24c8b6a8d471944351870303e24e1455347038e62196c32f86a3186e1c0c0db837f05620e1c3348651050e2a9c521860f059e07dc9ab4703870e0e24462865b16a6340c98f82b1056a0ae467f869903b208a43818cf8a63f1974599865b16a6197c1bf81bf1a224b8627d8b3c986f1cc468281b7263d1cc63518aa7186e1a8c2f585fb0ca20b3c19487310fde1c7417081f103f615145a247f78c3218fa351c6a31b621fdc68281b1256d1fde97081b71a091a8e3fb93e10cb6197c9ed8389070e1a8c1bf80ab05620ad415c869904264f2c3815323849a4b6696c87068e074a0c67b8d0319fe02fc1178c4b270e012c381826304ce026c64346a3a7b64a9c1c487f703e24f840db81bb037e33dc66b8d110d464f7408e81232646312a351c6210cba194435153db8fee4f84310865d0ca24f3c68393e51b320e4c69392b70372373c9ed86a386364f7c35193e6a7b707c405681b91b9e4f749ed8123264631929f2c08b0cd2197432f82bd279a0e6234cc6991ac11df63f1877c8fef4f8416a865127ca183c19487310e761fbc3a4871d0fee0b840fd93e8a7d74a6403b53e98ca249ac2f585fb0a8a197460084fb18294f969f0865127d249ac9f287f0a7d319749f3cadd09f62b9a9f2c7e30e664e829f1c5eb0bf6161c2a28aec8d47182416a86a2a7b7))) (q (ReplayFast.packedGroup 6 0x35e411d85cb1ac14fd602e803907ea01d29d2c5b526b602a402e865d246e102c6b7839f07520f5c1f48d6ca6b719749ad529d816202a432e865b0cbe4a74211842b084e4aac2e4856927ce37a294ed3e3253a1d543dd86d3274a4fd49c194052801501e1528d92a80b4fd494e87530f961b0c0b38491035a065c02e806d010a0a7405380bb26963484a0293fd8b364ff29fad29d0ea61f2c36182e9035a06dc0cb805d27f250246a38d19010a0a7405d80a6a53b0ba405880ad27ea501c94e8d4b81520174036865d1aa248dc2058d4f073e0ea46a583d6a8134e0c9fc8d3ca80f4fd4a0252db816202b4054865d1b9648dc2058dc7005a0e7c96d8226a80b0ba405880ad0152197410f802d081608e46fb53f5a7060ba40b3849127ea166c9fc94039a7a500611c8d90a7f302c4056929ca7eb0ba49fa52a585d202c405692a4a7eb02c4056805d043e08940ee854b265a4fac6ae82391c094fae2b48d4f047237ba6adc2350476356a9f4c3e907b14f962a58220a7c74ad49f18ce3047633c29f1d2b5037233b49f181b719ce16d466f938319c20a740d68cd90176065c02e8085014e1b1c3c687bd016202b49f28cdd03ba08842a593eb0cf216fa9f2d2b527c94f9e205802b03014f9611c8cf08b6b4ad4054865d0cbe16d49f493e527ce320a9f4c1b7035a4f0a2dac1ad00da4fd42da80bb269634822dad3f527d2059c24881ad0372065c058805d045e08ac69092e70b6a1eec9fc53ff88564aaa9fec5cb1a6d4fd605881ad045608cc9f793e902ce12440dc819700ba4fd42da87bb035a4fe469a53fb9a5a48dc69553f98da6065c9fbc05d024604229facd5b263e36429f9c7bb0e854fc668e931f1a314fbe05d8d348de7065c054805d0cba197c09186f302014fa60db93e905de4fb61198dd2a7d306b40db866927d20e629f5c5cb19e54fa695a93e5190602a432e865f27cf060495a81ad19b203440c68ca8a7cb4ad4115835319b94f8e32e8423084e33ac91b8ce8996b32d413053a5836e06b46938123032e01749d28cc30186040a9d2c0a927491bee6cc82ef19c516d614d81d9010a196c36286fb014e08642a585b50b924aac70053e18cb6197c15593b2a7bf1b1c125870b8f1a1c2a973c65f1a7e35fc04692e6a7bb4f7468a531f83be4c7a9eec3251b254f6e2058da2a43b015490e53d983be0a2a9e9c2a71abd4f3e067938a8eb31d1c3ac53cd8112197c13c825ca67b4cf405353cb80a24ee613e93a383be080a9cfc6c1014d4e4605d93ad1a354e1e6bf83251b314e0e0468354992b061c1a98c94a63f197c046827704bd30ce08f8c32a60f0b2414552e183ba4c1a94cc189192d1aee0c38c8c8d631ac435d5297818e0402697c3250495343e0349296996b00a40c04caf810a092a3fbc6090fed32b6045865d0cbe34ba248c1f3275a1242652c6690cbe0a3c1468a15854e09821aac65f06a912460bf849103e601b418a92b50bfe17cc0ad9397061912460f992b50116197432f8491142a04a409193a3195127fe9cf85c8892307cc65281b9036e065c95a865b143626f46568491196a4f3a248c65f03e6022c32e84910de703040c04491817619744ff865f0cb6286c02e81f3011605fc17486670bd617f408086cd0fb61bcc0e584fb03020344667818d0922328420c846a995b196c50d8d271a6219e46878d36994b4adc0f94c3b8fe21cce3f18732986f1eec3844c338252336250ad2b519b2047c460d3a7195d07ce50a81f3195a4e1c4609356942b07cc65688c11a064e440a68d04918307cc65688c1139b0194024807a932717cc2fe93d89183312c9dc81f3195a30c40bf85ff0be6196c32f88c119ae0c341898315062e0e4c67b81231436276c50c89bd059e0b8c39387490fb21fdc11c8cf900aa07741648202918307cc6568703019e264c67d822b1181264e0bf83011a09230667c871f80aa03ca0f9c17f03e60c5468246a384c60b021a9c08905024b3a0f9c17f1a0a0c5c1a98af903e64f8c689435381c61a8a0f9c1f306a6312a351c1f318961a8c1a98cf88d4701940fd93eb141d0d560f282af04c10d4e35191fc83e705fc682831701be30c432d865f1182286c4ed8831137a28640f987e30f9e1fdc2c0823b047208cc50a8d0319f233ec10d82c90d46080a0f9c2cf00ba30c40bf82e90ca21c7c39982e106520cb40f981f704560d4c1aa824d19f61c1c18087cb19ae1b449c148c1823e04a466b8cf706020e4c45fccfb045e340a351c0df0cce17ac2fe805908d6190624889bd01ca2b42248c0e301d627da0bfc65b0d4612444c9817f195a19041a888bf263e038c57d48bf8cce264c0bf865b09221a8c3208351195a17ac2fe8afb01d630dc5f946418cd222fc0e18667132605fc6568c310d460d2c1cb85eb0bfa230455380eb164e119c0a2815919ae190462548c18d4622fc0bf8993195a124498f8c330252312a0bfc65d0cbe022c46081b902fd23063518491132622fc94c88c1256a19a41a581c3072e17cc2fe92e1199e30ec08e8641139a32949e4c15909194b8632e8b330cb64b845a952998cb623045a992b503860d2c95b81b9196b33b433c8d0f19e51a76385800f0f1a1a72460d2b50cd20d2c0e183991182196c1a88cb52792337c94b929919b94f2665a808b0cd20d2c0e183990cba197c0c092b51952) (q (ReplayFast.packedGroup 6 0x50a66e781bd19cd509e35f80a6a84b10446e55423a70608ec6c84d5b8386356c0df86692843070c1cc541d830e4d329fed40b052e360a6adc6910b6a01b46ad931527f20c0417e81c08d2350749fe85cb0d21507e05e85cb1a415076348822f0466172c6d64cf18cba108c2138dcb0d7748dc6e346918d2206ec35d8c3398660a8c1528d6a986735f41508dd48d7733c434881af037630cc05880a90cbe1aec6be8d371baa3804a0e8d9304c2077c1158d5ca83b16d468a8083032e017495580a70d821f74382832503b2092c13192ae8d7733c434881bb186616d432e86bb1aea373c688941d1b1a0c94a0f842508524b1e9638df4a83f50746c681d90b6a344404181970152017432e80a70d821b0c3ee87cb0e0a1d4c128859b1bea48dc2058deb073e0ea42ab93e9a7d2377aa0ec0b10152197c13081df0456355235dc691035e06ec33486bb0731503e2618da28d7710ac67885b5032e02a402e865d0d76124467d940f261633fc99580a70b3648dc20586c32512342c1cf83a90f9634243a993e8a81f16d4967d31f045633e235dc42b19e21a440d781bb032e017404180a70d861b143e587bb0ea61e2c35d92cf281e349c9fd8d2ca81f10ac678819700ba020c05386c30f961d4c35d92cf0d8a1eec3c58691037602c4a0e8679281e130c6c493cd030e327aa0ec0b11b064f34a09c187192d503e0cb8504a7f719e42618504a7e3197432d8d831b1219e42618c0aa59f02c4054805d0cba197c1fd840b005a0e7c1d482611b0a357c9f793788d7710ac678819700ba020c05386c50f761d0c36187cb0ea61b043ee875f0d2206bc0dd80a90cba4b3c91b840b073e0ea420893f10d764fec0c38c9ca7f701742ab83d907d2061c64c53f180ba346c6958d2927df155c9f452cf810610ac0cb92cf1b964e0626192e78b361012967c65d0ca2196c32f8679064a2de41af8b930986130425d85990b1e35c461c8d3985e20bac8fa47418cba197c3a08d269a27166c5ba4cf18d2206bc0dd8c330b6a02c432e865f017602f405a8cf71a4e34c469b8d2119124f342088d1d0e8334b4192859b09862dd2348c6910e8130ce34881bd0e83337c1198cf08df31974212842927f51a463488d39281e03fc2ff85f306960c4c2da82331a2608cc115822f05de0a840cb80b100ba196c32f8083259e34849f793f103b20c9458683590e821d0c3e587bb0df24e0410c8c331a6d4b3e115822f05de06cca0980b1259e0c9497383931b024c7c6a252cf8cba197c9678b02a81f34e4a0793eca837166c6c1540f816203fc3488d39268a503aa0cc2c92589505e0d981bf1a4d1f163f187c50bcd505637e878d0daa042aa09c2331bfd5046131824aa81f08cc69a540d9a2206cc67b52cf8cb6197c58684fb160934e63488d1b036635d49ad80b101fe4d146b585b519f6020c0cb80a900ba197c69c8d5f04ba098c1648d61017a0a5c38d4d39816203fc3488d1b268a35ac14e81b31aea4d6c69c8d61072635a269cc5b519f6020c0cb80a900ba02f438d8cb784c6099c1328c8d259e34e2348c691196e50341c38d68a81b1a4465b93fda732358265bccb7045e4f9e1198daca7c701549c8c15101e532de1c38cb70456351265bc5b5192a3412348c123017616d40cb805d0d2232dc11793911a0e366494b86cd030e1f6c6e68c970d5a01d41a980371a8d4e460cb8691196e048c0e180b101520174334865f054208ac119939104ba4f8c94b86d1030e1f2c3a0839906b20c9464783531a794f8e2da8d12a723070c33492bd85920e6265bc6910b6a048c0cb80b100ba33ec6b59297257a1b4464681850f9632dc3a092ad2722357c14e93bf864a0d62348c1c30b6a048c0cb80b100ba1a4467d8d6b0106031c95e8c8d030a32dc95682632722357c14e832527860d4c69c81d525b2092a9ccc23b1af14e469e6827d2732358295ec5b5030e33ea348c2ef1b9a16d468380c7024602ec0cb805d257a01d434886aca57b00cc01c8c970832371294ec0b10152197c0e881d9277d37360e180ff0b6a070494e8dc507d20fcc6e384751b994a762da8d07030e106464b4c338a9617224ffc187191d23066c9931f1ab91bce2e48dae8b6b02c4054865d0cbe06e42da86f3272235d2379c1ad037206dc95a866927061bcc4ff88c108561cc495549ff8cba17cc2fe8085010e4af46c448c1a70606b40dc81b7256a065c02e88c11b06347405d89ff1866029a4ffd383016217cc32d85fd054a27fc6c94c33a7c606b49c18d1d02464f9a460d3e3035a4ad494e8c330246230294ed3fd253a4f8c0db8197016202b4054805d0cba197c0c080290056030420581010da61eec3628755014e0a7414f82211b9637542a58569265a371a9fec1ad00da02ec9a580b527fa3482a05c29d052636629f3d29d27c6065c02e93e70d854ff60b38491035a02ec644841127fa34b29f3c7cb0da20422379d383253a4f8c0d681b9036e065c02e8dcf1a62363405d8085053a4f9c05386c30f961b4437953e7837202a432e865f280a4f9c6fa54058162196c21084251bd63804a00c5690b914a7694e81b905d216d46ba93f91aaa08e46ff53a58b3637d294ec5b5016202a432e865f253a4e469c88cb51abd4e462da935b036e35ac9c881670922065c02e8085053a029c36187cb0ea64e946b8859b1afa) (ReplayFast.packedGroup 6 0x34ac64c8ce8a80b0d7434885b503820e1c0fa80b11aaa36da98bc69106ba07d498b94018cba172c9ff8deb280a4b6a98bc691270607d435081bb25f60a7419285b52616065c02e865d014e1b0436287dd0f761c143a1929f262e37ac7008ccf9a6248dc0c281871bea333c650859b255a098c1275317a5f60a7419284c3255219e41ad52a98cba4aa297dc65d1b8e373c91b84c31b951a869bc84c31b1907d62da869127064c2c0cb805d253e4bec0fa8d1519fe500414f80a683eb07d494f86912706197432f86a128222dd498b81bf1b063754a1c93e98b36372a98bd31727d15046a08931725f64a7c0b5942d037e50eca1b5411a62e5042a1ecd83053e3752a1dc691270616d40cb80a900ba19740e09283053e34746708d8d098632646c486d308161eec1cf83a90eaa0f5c1f48d84a62f07d497d929f0b6a1a449c1930b032e017407f81bb2852360c6ea829f014e1b043ee875f28724c5c6e554398b6a1a449c1930b25f6065c02e81f5253e37546c1829f014e02c405680a90cba102c9ed83a91b891a861e985f30bfa05a4350942d037e50b40dd93e8a86f50b40dd835d0d220e1c97d85b527064c2c0cb805d014e1b0c3e586d11a4a50d664c8ce4a85b07d497d929f06ba16d434893832616065c02e8d831baa349c14f8185030e029c6618c970d820d4c95687dd1a8e098c3498705285950ce33c85049a97098c2da869127064c2c125824f03aa35742cd8d4aa82306cc9f45401a5f64a7c34885b5016202b4054865d2862102c9ed83a91a114d9e9b38d1c85e7163c2cc82f299bb33846418cdd255a34f60ea941099330174091810283eb16d4348938326164bec0cb805d253e4e0405386c50f761e2c64c94312866364c6c49401280e0e9436087dd0ebe1a4c35f87db0e964bec1ae85b50d224e0c985805d06a634f401b84191b0a0fa420083bf02d607d40075433a53e3264a1883250b6a1a449c1930b25f6065c02e9381014e1b143dd874307a602c405685fb0be615b411282e906b150c634893830b6a50be2489409a6563452203c59b080d501e34893831a3a16d44ff8cfea803065c0d993fb1b194e0614e940699334bec94f85b50d224e0c9858197016202b4054805d0cba0fec205840d082232646c98d85054a4f6c0534c99873e0064015802d25f616d434893832616065c05880ad00ba0a74053938127b6342464c93f9030e06bc69453f989f24fa61e993e58be617f424953db8d861f2c3a9839f005a01741f493e507b14e062da869127064c2c97d819700ba0a7405386c30f961d4c05880ad27b606cc9f29380a7b716d4348938326164bec0cb805d053a029c35f87db0e961ab49ed8d2900720fa41de8075088e4dac08d80f4a7b716d49ed81bd1a22061c65053db8b6a4f6c641818719ad4f6e2da869127064c2c97d819700ba0a7405386c30f961b4435f87db0d5a02c4056812327b6342401c83e900e94f6e94b939385d2087a97dd29f07a616d4214842726763454700841103664aae65381871a6d4a7e2e5835c9b7b0e4c6d846f3870e36f21aec6910b6a065c058805d0cb60d7468186f31b3206c40dd81bf0d2a34846718da90b92355409180c70a9636b46d083ef084e040c91383dc8de71a441ae85b51a0602c437993271b5e35546d08427084236a46d181b308224bec69046f38d224e0c1ae8d7f053a16d4681930b032e02c402e865d014e1b043ee86e10e0a1d7c3798da1246e368c0068d551b5e356e2cd84029aab196ca00400d853a0c94005800d02e20ffc12846f38b6a1a449c1930b06ba35fc14e819700ba029c36187cb0ea602a432e8dad07de1bcc1ec839f074a4f6a379c0b10cb6152c2a686f29a6b00b410f4cf187a617cc2fe86a1835e06cc249435d8b6a1a449c1930b032e02c4054805d0cba196c6ad835d0b92152c2b486a1052e34d40d98cf1014e1b0c3e587531aaa08ec9968df707be0e7c2054d55847637ba678c691270616d4334865f19e2342c6f58d871bde108c1928de9269a10442068267051637641fa8a4899e31a449c185b50cd2197c2138421281a36346ff8df5064a0fbc2088ca1051633c269acd5b272533c61338a488d430d7434880b10cb617242b4854b1ab616d49c1930b032e0174a0b8cf11a3a34d46958d3105261a82678cd5b282e0d7434880b10cb617242b4854b0b6a4e0c985819700ba06c49fe8dd31b8e373c350c3ef084e1a841ee435d9ab616d434893832616065c02e869527fa33c434893830d2a4ff46ad866925561be41ae83988df3109437c435d8366356c348869527064ff495585b52616065c02e80a70d8a1eec3a1835d0cf250346c6832506b20ba49fc82351aa90d762da869127064c2c34a93fd032e017405386c50f761d0c1ae82e906b64a7c11a9408a53f16d4348832527f24a7a955c5b50d224e0c985819700ba34dc9ee81b31c024aac05386c50f761d0c1ac82352549379e1eb83e91bcd4e06054805d0cba37d491b840b1bd60e7c1d493e88df3197437c842b27010bce17982ed23e94e0621481b3258d4b6e91b8df499e3505c6938d071baa360c6e781af19e2339c05380c70d821f743af9381032e33c405386c30f961d4c9b192daa85b1a449c18d830b6a4c2c054805d0cba00dc0ea800f049a0e7c9e0c59b278150ae0919296a6774cec6f884211bf1)))) (q (q (ReplayFast.packedGroup 6 0x6940418651064a19e4125825106be16ac2cc8d389bb7197c0468dda9bcb08bc6dc83871b45376e1aa82611ae2077c1158d509bb308bc6ba4b6396c6172c6d4823b1bfd34a611d8dd296c734a4261816d0cba376c91b840d16c637946ec83f51bdd37961f783e91bc935b602e8427267235b2957c0bd016a32426b6c05d0ea60f641f48d6d045e3672952cd7f253f08bc6af4ddb856e0ab46e6cda3045e35c2694c4c300e2172c69487898cba1e225b1c65b0cbe2d8c27d8b589a970e2c6d14d2b993e061c6964789811e102c01087889a53368c11d8df699e3197c0468ccf84c2007c3714789811e02ca371c08d01651a4600583d68b6b09946e042818cbe02341598261005a197420541f58bf617cc32d808d06aa0acc052c5730b9101c62da80a5017a02d40388d03190e10442e5943080e3029405a80bd0d2202c432e865f03ea06c40d98cf1269a0a0468c878900e2373c6fa8e01064a344a038c7890502029405a8cf1269a07d40d8865d0cb6197c6948b7516f201c433c93e880e334a40cb85b50d224e0c985828103ea06bc0d887890162029405e8cf11a32333c37187cb0da233cc063805d0cba197c081807116ad34a60fa81b101621a4405280bd19e234643c483251baa02d49a68dcb0b36325c140865d175610646e283f51ba51e260588691014a02f46788d192706364c0fa81b11b0606cc6c68679035e338406382810142065c02e865d0cb614143c48baf0f9601c496b4d199aaa172c6d0428199e207d40d98691014a02f405a82811a6a06c497d934d1a3237d433c8c9f27061a84192865b0cbe2d8c20c8ddb07ea37da68cccf103ea06cc34880a5017a02d41408d3527061a840d892fb064a130c2cd80a5036602d4650865f16be10646ef83f51bfd33c667881f48e83104465046c98822329a34ecdcf192e130ca12435d9b1a323c26184111b110a062e58c911b521044a0741f5814a02f405d8d2103ea0e1c69241f5814a02ec05a8c89082234b40fa83a3083234a20fac0a5017602d464484111a5a1a449c18d1d03ea34dc2cd80bd1a42027c2da930b1a4e1d041928d31037a3364063835d1a32077414092ee86bb017401b81d50d3a09420fac0a50176507a052c6910b6a02c432e81f5014a342c91b8d55286102960fa835d0b6a1a449c1930b032e02c402e80a50d9206bc0d881b302d6500405386c10d8a1f743dd86e10e0a1d7c3c58d2b1aaa197469592371b9a333c90580c702e20c946a54ccf99e6333c6ea4dcd9b064de46c693fb1b2534ae6748d871b8e333e063832502e11b2694f8ccf037a06fc05281f50b6a1a449c1930b032e017432e865b0cbe4c5c3648c9d246e32a49da80c7064a2de45ba81710b721b8c69b87cb030e048c34b86d1194e4a5c97a92a4993b34aca0e933a8d934c5c94f80b10d2207d466781bf02d606f4052835d0b6a4e0c985819700ba197405386bf0d821f6c3ee86ad0dc21c143af86c9193a48dc90580c702e20c946938dcb1b9a048c203800300e9482e6738ceb1b6f00342034c9d9b8e0c9464e4ccf8d224e0c667929f016207d40b59283053e0d741c38d80999f4a7c348835d03ea500405285b527064c2c0cb805d014e333c1c381bb250616d434893832616065c02e80a70d821f743af80a50cba482c6db9237255e002c063840719d54abe69285b50d224e0c985819700ba029c36187cb0da250d26dbc1f51b6d482e34893831b01333e36287bb0f161b043ee875f0e0a1b8498581c1032e197428186c9199e356e6e392371a974b9c6e54ccf8cba196c32f8325193a2de45ba92370e0719e49d246c99a6e3754957832504c605c4004824a8a07197432d8d831a3a4d9c6c68d930cf2140c0e3870314050bce36480a6814b07d41ae85b50d224e0c9858197016202b4054805d0cba02940d781b103664bec0b586a12802029c36086c50fba1eec37087050ebe1d0c94f8ccf246e34d469e83250ca213ac6648df51872130433c920b05e60d7a69ecced098633aa69ace0109864aa2667d3830d420c9432e8df11bd6130c33c8de906be102c1748d34995333cc2128cea8df34e0c6c38d551a7905ae0b5829d053e371c6aa8dd482d74e0c6c18d871aaa4e02052cccf037a32a494f80a50df234da052c691270607d469e80a502d605b41ae85b52616065c02e8185030e352c212934d19d6332c64f8353255a354413181d50496353e38387cb0da232626a5c187014a05ac0b692a9255e329c1fe82630502093c6ae92f50e0e1f2c34b4d3da6f210946c94ca9999e06fc34893831a9632a466ed381287932a66678d4b02da07d41ae85b50d224e0c985819700ba197405386c10d861f743e586e10e0a1d7c3689317193a48dc6548d37282e34b4664c00d1ab532a60b5816d037a0d742da869127064c2c0cb8185030e32646548c8306a6337264ecd2b030a061c6648c9d06a64ab469e8d4ea62f1a449c1835d280e0d4ca014d4b83ea0d7434880b10cb617246aa8d2b030e32741a993ea999f16d4348938326160d740fa9401032e0174350931703825014941829f014e1b043ee87050cba05b46a58ccf1bd5352e0b685b50d224e0c985835d03ea50040cb805d0d424c5c0e0940525060a7c05386c30f961b443a986c10fba1c1432e84c3282248dc6968185030e332c64f83531a964ab2a08c16b032e) (q (ReplayFast.packedGroup 6 0x1b246c15317818e3262981c0a70d7e1b0c3ed87cb0d5a1d4c03a800307ad4bee32e865b2402349a97ac1670cb6197c0cc93471a4e0c1c1bf52a58cba4b0a6ffd2d5016537ce32f8def9b120b2412e4de785de37962cd8b0a9a9701a46a54ddf8cba196c9008d209913197432d92011a3a1b246444ddb9b261b2465340a58bf617cc32d80a499931b84382875f1991355615b8d549bab0ab40594dcda6ca072a6e2d20107310d760d1808306b933260d180831991029615680a49b17197432d8411240235b69818c8e99e3361c2438ce1018e11d408181271b15333e02e86fb1b4e338c093810899970a9c66740378de600da5b1c65d0cb6143a460cd93011a0d546be822b118113061e984210981239e14b82a11ac11d061598cf08de7197432d80710a1d13060fa8d8886bb031c1779312806f2d8c01b835d09821b1c6e7869d8d3a1bca363c7410106068c3634741816a1d02363ce01053e197491b8deb0852017405386bf0fb61adc3638da9082230e465046c78cba48dc6658e011bd610a414f805d014e1b0c3e587530d8e38046f5842900ba35d42ab83dc898300dc1ae8d8d011e0d546ba88e70981332e32e92371bd60fa42068dde91cf01c4153878886bb2d8c01b8e0100e2197c6fa835d017602f405a8d311b5232841c580891b9e1b246c6859b064a239c6658d4b855202ca69cc54d1715332e7008d751996153c6ff4ccb8bf617cc32f856f17152e3e6ba8e010bf617cc32f8deb0aee1d0e2ab8b8a8d930a9c9e6435d96c600dc6fa835d1b9e1b24379cd750de61a52364c0370d3b1bcc260435d96c600dc7008425010601740d182a5014e1b043ee86e10e0a1d7c1ae9383199236321aecb63006e380421280830346017415280a70d821f743828d7506ba36342cd832503b209421aec0371aea2d8c70084250106068c02e82a5014e0d74260c22f1b510d7604686bf0fb61adc01b80830cbe0a9c9e6825d1942098c479403796c601c42608037171e0d7436480b50d3a0ad43c446c9806e2d8c2608b8f06ba166414f93ff034a020c02e80a70d7e1f6c35b86c90d2a366461c869c8d9313045c786c780e20aa43c4435d834a020c192835d0552352c047865d06ba102c01682a9053a4ffc02e80a70d921b1436386790f761e343a187bd06be16fc17480690a96088a364d3ff053a017405386bf0fb61adc6d786c91873099c4794b8f806e13045b18c39171e332c05a869d0556352a665cb63098200dc61c8b8f0b32023c32e840b07520e7c148923727fe0694041805d014e1b0c3e587531a720aac6658d6d0aae1a6269ccb630b32017497d8d6b27de37125c7c08f0cba102c1d4839f052217cc91b85fb0aee4ffc0d2808300ba196c32f83251a72029c05a934d0d9219e45c78557268134e614885f30bf615dc0d2865b0cbe1b143dd87431a7219e41af8b8f042e36166b7854d1af134e636187cb0ea64ffc02e8de71be11a6634c8d68999735bc1178da0987313041aec0710f1100de32e84c1246e01c42f9865b0cbe17f401b835d2706360c15a837f060e124a1aec03706ba30e415882a71ad608bc6cc4c3986ba130432e808f0cbe30e22ccd2831ba90d7601b84c116c64ffc0d2808300ba364c6af8d8305461664665933906b9166601b8d8305564a921aec6d100e2196c32f837f05d24c84670939d1b0100de260808f16c64ffc0d2808300ba19a432e80370522102c0168019073e0ea42cc938305521a846c28d7f00720fa405e835d014e024435f828b0fb61adc3a58097077e322c29782068b33130401b8291015e16641538d391a9710449574d3996c617cc32e84c1246e023c205802b27fe0694041816700e201742fe80a70d8a1eec3a18d390cf210440b6835f05d2124c2448119027e04e49b54d399afa08bc6d7459996c616646c940378982023c5b193ff034a020c02e865d199600dc03493830d424e04053840d1b0a4f6c2054ccb811e01c432f80b5199e0d7201bcb63069630cc32e84c1011e4ffc0d2808300ba197c05386bf0fb61adc01b859918730984016840a91e700cc04b45998cf22d8c2f9865d098248dc2fd85770cb6197c3508d5f0aae05b45c74037811e020c32f8d9304ba098413181df1aba104401b8097194d130626188f30982372c15a82ab1b9913062618d4b1b1223cc1488b631bf24ffc0d2808300ba0c9433c84c10552368c05e80a70d8a1eec3a1835a89832d8c2618df90cf2352c6c4832511e60a4405793ff034a020c038805d0cb6197c6b892d70976029c05d8d2d09820ba41778d3d1b7204f44ef811908fa033c6f9812b199513061a585ff0be6196c32f8b0d06260c2c09e806f13bd12ee2618d710cb619e432f8325172616642c78c39097613040d286510d8a1eec3a18d3906bd352e5b193ff01060694479829100ba130c1538da3017a02ac1aa8d711bf20ac46e5867911ee153c6fb48f7814e1b1c3c687bd0b7d23ce5b184c31bf212ec26093ff034a020c038805d0cb6197c6ed8d89053e23cc6e5837f05d223dc05386c10d861b143ee87cb0f761c1436887431bde379247bc0bb017a352c69648f39b12196c32f83250cf223dc47980b29bdf37bc34a52d79bf217ec2f9865b0cbe4b5a6edc4c31bb54b5e2bb9343171d37be183838b1a7a50ac6964de59ae237bc6f28dca9bdf35c40ec829f1872) (ReplayFast.packedGroup 6 0x30e60fa86b7045e4d6a363c26714991ade06581f50cd2197432d86b71a26108c6e28da88d6f07d406584270de636a2260c1f5019619a432e865b09824ffc35b8429084a371435fc65d258d1ade334865d0cb61a666e28e008d234c9c6d744c183ea01c43a084c126f2108c3798d8c8983109c2608d8b1b19101e3a08d7e83eb032c0fa84070d221a5434c4691880e07d4038806d0cb6197c15c837f0d220bf498a469183ea32f49cc440783ea032c01b808300ba197465b869127064ff405386c10fba1b84382875f199e1b1c20386b71ab6166235bd3fd196e020c32e865f064a2dd446c817100120314063824b04c6099c132934d193a482c460859b192a121c6f444078d8e333c65b808300ba07d4065869127064ff405386c10fba1d7c35f87db0d6e00dc66a8599080e372c2088c39192d33563638ccf196e020c02e81f501961a449c193fd014e1b0c3e587530d821f7438286e1006e197432d865f064a2dd45bc88d902e2002c00480c50496098c1338265193a16cc1ef4c9d99aa329c6ae805501351b1e6678cb7010601740fa80cb0d224e0c9fe80a70d8a1eec3c586c30f961b446c186c71b2600dc64e943319291b1e34893831b06333c6c98cb7010601740fa80cb27fa029c36287bb0f161b043ee875f006e19a432e865b07324804a1986c6999f07d434894231a520adc03489fe8d2307d466780370d2232dc041805d1866029c36287bb0f1632f46be86f3286635d265ec22f03e91a4665b81f5019632f4a058690999f08bc6b54cbd83ea33c494f4cb78346066497d8a7a8d2300dc041805d0cba197c05386c10fba1b84382822f1ad60c9446c8171001232dc12541f5819607d434886f98d2a4f9c6b0469183ea032c15c8dad0d2234641198d608d2301c415c865b0b92197c1bf85fb0be60f4c2b982fd1b2d07d60658037010601746cc81a303ea36bc15280a70d821b0c36287dd0f961eec37087050ebe1b443c586911b42344c37c93831b6e35fa37ccd991b5e068c01b8d61199e50cc6d44691819636640d1808300ba07d46d782a5014e1b043ee875f006e01c432e865b0d224e0c6bf816b1bd51a4637986f883eb032c6cc81a303ea4e0c15b8d191afe1a441f78dac83eb032c6cc81a3006e020c038805d11ce029c36087dd0dc21c143af81f51a261d040068d7e83eb032c6cc81a3006e020c1e981f51afe4e1c348817107da0fa406080c5018e369c6ce8cbd19c604e402b929a9a4b0c941778b029a2719749924699845e1a62667c48708ea333a678c0710e811be61e985f30bf615dc32e865b1b3235846d78da90d3b19e42ab8c0a8d23020c02e80cb2816029c36187cb0ea61b043ee86e1048a00dc9c3869082d736644608dae819700dc038865d0cb60af40658069055205ac34e86f91a3227fc2cc80b312ae16e44a649ff806e01c4678469d85520f4c3c485cb267505ae06582a900e205ac0d192f507164cbc53d416b81960aa49c18069057a00dc038865d0d3a05ac1c58d19250627fc3c480b3011225342cd8d2a93ff01c468e80b3011227fa0b5c69d01960aa49c18069057a00dc041807100ba34640b580a70d861f2c36889491a2633c461e49498b321e244a480b299e3197432f8cf0987b197432d8d931b0619e44ab80b29183197432d865f064a19e45bc469d81960aa4038865b0cbe23041bf83070b964fe45b1869c9183032c1549383006e020c038805d0b96337405386c10fba1d7c69288c1187937ae28786c69183020c02e80cb27060aa42e58cdd014e01a401b80710cba197c67888c09a4b360c2cc8789080e372a4a4c9491b95344e154938300d200dc038865d0cbe325464e8cf1864a23640594c9d80ba33c264ac65d0cbe37ac6c68e01246e0c946898df4987b1b043ee875f01964e0c37986c7806e020c7008d8d0d8e37d4203c3a5080d230636287bb0f1600dca1988c094f7068c0d28dce92ab166c6c046bb870e0e2c69240cb81960e1c6b480cb070e0e2c1158d25192a3512065c03700e2197406589550b964ed433b86ba92ab032c01b808300e201744aa8dcf25f606642e58c330cee029c6e386c3090e1f2c67386d1262d25560658037010601c402e865d034a172c6198599014e1b043ee875f0cee371c03592371b96252405982a725ce360a4a4c65d011a506c4a646778b3235ac32e85fb0be6197c1e985570aee25144a48c0716e602cc1538d83058a091c53d40cb806e01c432e865b0196143c33b47038cba196c9008c9c8cef19742e593ff1c0210a421292db2671032e379803700e2197432d865f0b96032c6ba8d7d0cf22de44aa895701660c949e940cb8346020c02e85cb1866029c36287bb0f1600dc32e865b0cbe032c1e992370cee30f41928b750e062de261ec06b00e203340d18037286519de0d1808300ba029c36087dd0ebe1c1437080371182003495440cb986600dc038865d0bf617cc32d865f0aee4ce40658557128a2dcc60583250aa719e4066c6e31b19032e36087dd0e0a1b840d1803701061974328865b0cbe380461e88c1064a07645ba8b7902e2092c5b98677018a033406582630b56154c8fa8cd503164bfc653400d801a10029b2c751268f1f743af46918d2205c29a0c3931b854ce632e865b0cbe37ac6f8867916f225541928d870dc70a9c3714c8d9abe1b246465321992e))) (q (ReplayFast.packedGroup 6 0x7c00b936881374cf404b40718bf617cc32f807101361adc0d181a114f6372c6b58d830b32339c243859b0aee371c260855702de2e2a04dc1251a0e069c065809b19ad04960d181a114f6339c04dc487014901c698581830b961adc2dc867700e236c41c98093806e3194035807b0092011c9b540718bfe17cc18980710cb6197c19280931ae233ac6fc806103b2031c1778b0d161616cca0a821881270c942ff85f3062601c432e865f0126026c5ba82eb0b360bbc6be409b864a1944049809b08ea0ffc6be8cdf26ba35cc664805f018e1f746b486cf0726040c0928d1a87ff01ac03082ef19e632a46728cc90fba1b041c980a719b202dc03d804719050d7604d8c9511824d0204dc4c31a7a0bbc6ba4093864a197432f88a1114a2c0c58583fd05d6166c1ff80c71afa07641ae810b0da61eec34d8709001e092c018809304c6026c653467783062d8c9f246758cbe0bbc6748cf305d61d0a328c0370cbe31646248de718f916e62e586b70bfe17cc0c1831300e200dc32e865b18b6360c6c48d5f19c2364c03282ef084a0c8c1e984bb06ba480468e80b7191e154e023807a8977197432d8d8d0d42101e33c8b368647364c61a865d0bf617cc328865b0cbe361c2bb840716122cc45a78b4b0646131425e86750b2e16348fa44318bfe17cc18980370cba197c62c8c4918ca482469241838306172c35b85b90aa6060c2e586b70cee16e403884bb1a4e10c4a0944bb890e0f4c35b930b0d2a1aec6b88d2d0d7e01849ff88c10976029c21880b7193d1aee19284870cba197c212859b11ca2dd42618cc91a621f7436080a7016e10c465046959a6e10c40c38ca68aa704ec03385ff0be6154a33bc5f30bf615dc32f86bb1b9635ac6e385990cee155c2cd86948d7717cc2fd857700ce197c19286bb1ae237a46fc855711c6491a35dc65d0cb6143c348c3250cb6197c348859b172619e45c746918be617ec2bb8df11c02130c34846b7a81207ca34cc4c10d2b05b45c546918cba197c19288c116e635f42a88e048b7300dc32e85fb0be6197c62c8c6518e231f4192859b16ea482424385770e8631b22a9c39306160d5608c801526d900363af87050dc2130c01b800d18c9060e0c18037242a316a066cd891b2610946af80610d861b143e587bb0ea61e2c06683551b1903366c48d93084a033467f45039b2617ec2f98d870aee101c9f841839b12172c6c984251abe018401b8c5b19fe01c49858d1d0306029c05b8431191d124609a80768863011c033807a8307364c2128d5f00c21b0c3e5875303060d562438d87074a101c1ef41838d8a1eec3c58d93084a36342618502819b4fec6c1407180e20a7414d8d6a80e30d546c1403780e24adc066818300e2196c32f82b506fe0bf401b8d0488174f841c3830e83071a640c180cd006e01c42ff85f30cb6197c155837f070e4f1c18742f180ba029c02e86c30f961b449c9810085d7154c67940cd80e24adc066803726ad060e01b88be819b00dc24880710cba197c2e582eb1a0e1664045818300564f0417580cd054e360a175c5cb00e20bac9c182a9256e1a42175c03700e2197432f82eb05e2023c91b840b1a1600ac0c142f185d6172c03892b7006e01c4685869500d61b8a175c5cb186600dc038805d0cba197c2dc83fb011e102c016802b073e0ea49468d091a2a33ec944803907d210a41ef874f0ea21d5c3ed87dd0f1a1d2c34986fd077e0ef450a8037092216a428f8c3100ba19449858cff03b24ddc007823304560bc4175843125911a6603892b68d2b00dca174691806e12440388d150f124caa2dcc5cb00e24adc01b84911a2a33ec967932a8aa7166c67044079b26155c6af43558542357a0b5d2e50d59033601b80710cba197c6838d8301164ca40c140cb834e06ac67692b51a2100de03880cb017602f401b80cd255e348404486f905720e246ff40cd806e032c05d86ba806f032c05e80bb006e101c06683551bbe05ac6d44355806e101c2a9807106aa0aa403489488aa701c401b8355019a197432f832511b2352a1aac35527da35aa260cd6b0b3219742fd85f30aee371c2ab8c0686ab033412280370196101c05d865d0cb6197c1928b7506aa0f4c91b84c11182166c64a92011a5913062038d7d080e08cc70243558cbe197401b80cd064a101c2fd85f30aee2dcc203865d006e197c5ba865b16f216cc6be80cb017634dc2ff85f300de085c4e98dc3160604f418940cd819602f406692af1afe02241aa84c0819b01c401b80cb016a101c05d8c89264203340349383055230f46c640cd819602d464680bb1912101c6ed8071006e197432d8553267201ac066867912ae02cc15382331b21154e32e85fb0be6196c1e985570aee25142a98c0a880f032c05e803700e2197432f85cb080e4abc6cc8089064a235405982b70983358406580bd27cd07d697687508197032c0fa84c10b724a0c34a8691045e4d722dcc4c103ea032c038806d0cd2197432d865f05720dfc3c4869905fa0e7490093150b711a6637985b9045e4d6c6ba45b99b46108c6d444c183ea032c01b86690cba196c32f84c10d6e4ffc381832516ea2de42dc86988e0707d435b93ff0cba4ed42cc8dcf246e10a438146b7898207d403886b700d2355415b878913fe371c2108dca8d6f032c334865d0cb6371461c8dd90d6d) (q (ReplayFast.packedGroup 6 0x92e2e5800d00d2092c12ec66700f6011c026841e84974e0c66e82a900d200dc2f585fb0cbe31f462d84250b360c9466487dd0f72092c63685bd18f6152c110920503ba31a42a18c550a662e12125c425006e16f42a68c7a824b4b8c128400d824a00340388cfb1a0600dc6258669072a05bc1148cf8830702348f94105809a47f2006c00d00e204146b5414780ca012c03d41059b3208c46e9400d8cba196c09292010019033626284bd23e9032e01b8c5b2412230463b400d824a01c401b8669072a00346388d711b4605bc1148d50801b01c43348395024a003401b865d0cb60334065810518b235d403284c30cf2254c95d8146820b032c0828061028e12ec9e59370828f1094082808d11ce068c04186690cbe01e4057814702a605bc147825f002e01da0a3c037241231dc9b980a70d8a1eec3c594328197041401b8c7d02de032a082c08d006e197c62f815302de041400b8047194a097a082c03723fa317a066c0710cd20e540928037020a051c0668c591abe0c8c0c1414780e219a41ca8125001a17fc2f981af0626051c1ae816f050e4c32066c071001a0494082824b084a17fc2f980cd04ba0c4c25d835c84bb10940668089001a01c415d8067016503360308071024a041400688e70346020c0a38183191e02e406680a6849700dc334865d0cbe31f46c993dd1c0205bc26182871aba09945264105898235fa065cd7d0452357203cc08d0cd2197c974825c801b0414038800d011a0acc32f826103be049400b85f30cb617f40d781b30b9201e4065803726e23162082c741001901e62a581d1003e005c47381a3006e317c6b08ce30df6018406382190dfa1e3403c86d502360412006c071001a35c46d182311bed003600680710be617f409281af0366051c1258431008e032a125cd7f1abe08c46c8414780e2051c0c184c0828f19a414585ff0be60c4c01b865d18b635fc6af8d8d19c2130c1778147147605bc645400d80e2239c0d18083006e00346388d711b1201840ec83252786092c02392131b71092e6c48da30cd2197432d865f0516327c13380b9149a092c52b87050fba1b0405384ff240237d2006c0710cba196c0929201080e13040c183230cba196c900807111ce068c041803718b210c49048c7700c207640a38423001a04f43ee86c10e7e029c03383250346020c9df82e9023203040b886e50f761c2415f824a83070c9403888e70346020c334865d0cbe0a2c281818304ce02e4526884714a6130c1fe8d75014e07649ef4503806e197432f92090d8e3102260c3250cba196c90080370cd2197c62f8da900ca130c0a3815302de0a1c69f8a4d04d24ae46484407880e051a25dc0472425101e01b8c5b02a6073a1ffc6c5014d0c8e02380652422051a0c1c6690516197432f8c911942130c5268c8b028e05be0259212828f19a41ca412580e24f0a049c263261901c601b85f30cbe17f403880a90162065c0498d071a1a312c67d808700c20a842e586b71a2a4c7c364825d04c2109467c8c8704c6005c01e809b016e503467b84f9035e032e907848c812701c405880a9006e17ec2f9865f0196049463285cb0126360c130802d07fd024e09285cb276a166461980711ad64a746e5803718ca032c0cb80ad0b36024c0a394170aa6018401b8c650106325c05b80a70d821f74382807b049a012c1348d46828f36f40e04093835e024a092c071016202a42ff85f30b9604946b88147062633ac1778df31bf217ec2f9865b0cbe0c945868b0b0b6615bc5844147824a00dc6388db902824df2092c5cb019601c405880a90bf617cc32f8323036604943648261005a0ffc0b7412580e20c8c0d985ff0be6049418985cb015a060c2a985ff0be60c4c0c1936b028e4a82191c5ff0be6049418985cb01960f4c03880b1015217ec32f81c106460984016835d07ff15bc8ff435d806e197432d8c59189231f49048c7705de101a191c323064a0d741ff43239b26357c67082ef097504962e580cb07a601c405880a90cbe06bc0de83230982005c023826102491306056807a824b35b40928c9511824aaa092c4c302490ffe32e865f16162c0c2cd8d34864700dc63e920918ee31444608c5b0d920bae0c38c4082df00dc620818718a1049665081871a61032e04180712662029499d80cb1b9635ac2cc8dc7253a0e942ab812519ce031c175859b1b064c8498f8d47007a05ba175c5f31ad602942cc8dc70aae17ec2bb865f0d310496052859901fe06bca148d27098613042cd81872641032e2f98071014a17ec2bb80b1015217fc32f80cb1ae237e49a183ff014a37e49a185f30bf615dc32e865b037a37d433c92d702da302a065c071014a17cc2fd85770bfe032c1898125036616e41758245263e0c8c2818d1b030e3232281c2ef27790c8e1918d8526a60c8e32e865f0a050bae2f985fb0aee197c17583231ade357c6bc83250b3634e22dcc5f30bf615dc32e865f1afa33cc6f882ef1c0a1544281cb0902da2cc21ffc31319d60bbc58483251bdd0c8e1778675064a3382175c65f06460c946f24183806e316c1928650824b4f94065c071014a02c405486690cbe06bc0de81250d22060c13080cb072d060e2818d8c82df003c34987dd0ea24cb2038c65f00e2023466541258be617ec2bb80370cba196c62c8c7d18da482434e8c768197) (ReplayFast.packedGroup 6 0x1bd6042829700ce3a9c84a90d1017a068c19281851fc6033c08c81bd22c61bd4350c7dd0e0a1a8237ac05d0d821bd439f80a706b6109c27e915b039611f4096916086470d5408187410d7e04f4191474386920a1a3a0c1030d7e04f48a546bf835e073a1aac10306aa428c35f8f790dfa1c0c38bc18721b11c0e03381af0276046237ec0cf03123fc235fc67722f90d5608183550d7d1b960c38f7086ab0d5436686e50df708c485e46e58dca1be67c086f3830e438a372c6e100ce050408c92a10da51b8606786d38da6061c0c28f208da73d540c48fc48d9b1b34368c67721511b36033867706ba1b2687181851ff50d5603381af02760d5235fd095242a434435f86c7830e3daa35fd14b0cef011c9c44103820619dc8aa9181216245cc82b86b721d61afc362c1871f0d1afe85880c70342020c049804700ca4c240ec829500c24c8a35bc2292256012c351d213231519de33b90a3227e45ac82586958106068c19280c700c20a840ec82ef0d2919de28186770d46426c7b8822922261adc0c390d48d6f012c35b46a38d46409479690510d7e1b0e0c390328d7f05bc114903a8d47076404282970d323d0c05c8267049a1c143ee871905811a7634c82290d3a012c845469985de069c0ec808500c20a5c19286988cef019484a8f6b030e06248688fe3009248a2281c065008e140c33b909b20924c2402382970ca21b343ed87170d6e435405f86a326191ade909916c8cef19dc35b90248d77011c03293088d6f0bbc0d381d9008e0a5c35b907b0d7e1f2c35d90a88d7f0214383809304991aee03080650da2092c9658fae8d6f011c34ec065242242a233bc1d9010a0a5c19282510e0e1f2c368804700ca4c2402380650ca2414425d9033030a4b2c7cd46518346018417792968a07140c84a45b980be4b62281c04700ca4c2482080c700be068c89d8325052e4b64350410382061942260c0830a05040e2dc84c1227e44ec75390952082021419281a3018e1adc0b8810321a206147f18d4f009e021414b8251049e07440ea82630406441a081c05d010a0a5c35087070f961b4433b91630d3a040a33bc7050fba1cfc36086768d43021435046b7864a021414b86e50f761c24350c251049e07440ea826325de441a34ec11b240d1666989810b09fe1b54218835e898313042cc4691809e03ca2ccc5990542020c0d18691064a076412887050fba1cfc9df46918cea45aa2dcc6510b72130489f913b1d4e42547b58297010a0c9405e8267049e1c143ee8719052e0b0233bc0bd00ba0a5c05384ff06b516e62dc86510106068c33b913f22763a9c8208f6b052e0c9402e80c704ce1a4412746778346020c03082a10cee45ac825832503b21a66063869584a21a4698887068cef0a8403081a3010619d419281d904a21c1c3e586d1045e393c063810a8ceb08bc75d4651a2aa46042f5c22f1dbd16e684a85999cce08bc851450382e2140c12845538a1e10fc2704503986e1b92260c2ef209608bc72744318f1a1d12205d17d064708bc76a42eba29601ee1779050806300342ff85f300624ad42054031801a50641758031001a0e1c03e8047254e01ea018c431001a0aac32d865f05d60dfc0df81bb071617cc2fe8323006110c600683870b9625549414323a6d64a840a7848c85d70c8c00685f30bfe0bac18784c1071610c2260c00d0be617fc18792d5001a06ec15584bd811202ca218d2d5086112463a3876688630d749b54407809647f21aec04909210c8e03e82eb870e0032018c03718a20bac0f9400d801a4eb433480310731092e061811d020100c600693ad006200341918db1006e3194656806900ee0aa495a81590496264c6e743238cd20e5c0188069001a4ad40b385f30bfa0c8c0bf93bb002e00a494681b906ba4f2403b435d80624e0c01b8c7118b6172c2cd8c7c864700c41548323001a32b4034807702b24ad42f985fd04961232191c03105524e0c034800d006e31c462d85cb18fa092c63b86790b3600dc95a8c4918a2196c18a8a1b023a4e9c622424b811606e405940cb8cbe2852018c00d275a00c203ec03718c500c600680311b96022c32e865f00fa059c95a85ff0be60c4c0bf8d830b36172c2cc407d854e32d2018c00d256a17fc2f983130cd20e5c018807d02b24ad42f985fd256e06e4246407d80ca022c32e865f26f500c60b3817f006e31646388c5100c20a84043819d0b9631f4212859b18b64ec498f86c904c6315462080b7007a026a006c00d270601f468686b71aaa342c031842101964f0c6818d071a0a00dc625938319fe0a74985806902a605bc03b8cf9002a00c4023826506ba321c66b80b9034e026a065c07d001a4e0c2e586b680fb01f46d8807d001a0c8c01b8c6500d2054c03b8049008e4a64661407d8646032c006824b00d219a41ca815300f90d7603481af06020462065c35d064a092c191800d2706032c0068669072a10c400b8406819700dc32e865b18fa48040654407a706101c04486690862077497b44319aaa0adc03485f30bfa087c180934e880f00dc62f86690cba196c14592010a050d76191800d270601a46c0803718b6054c1ae807687fb06bc059435d8092011c65c8189191d0c8e334824b073109760ee820884970034034803704960974632424b801a01a401b824b04ba31c215fc0172405))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec8a5407780ee093c18890a322d646040ec829d064a0ba43504311862219d42f58f7121aa061c84d45eb8cea093c14a831103b217ac99f87190d2241ec7a180b704ce0b02348c24f00ee0ba40ec8295062217ac38493f30cea1a445b18699830e43aa348cb631f0d17ae12685eb04ce3d0a33ac24f0cea08a4117911322da05bc75d4675849e0c4403b82e90cea1a44114822f211642a40b78e668d23076414a85eb0e124fcc114822f16c63b7c9ca912a8ceb093c188807705d20c2433a90b1204a1a74348467583b20a542f58707263a08bc33a86b71dbd19d61178229034619d45c58e4e8ceb05bc34c903a8bd70944126832504ce3e1a188c24f00ee0ba418885eb2302428c8b58ec7053a0c940ec82510e0e4c74115917d223a014433a90d9030a3fc437a904b171f033c5a5c13701e51bd60918b4a8ceb0ba48c090a322fa1bd40d1916b064a0a740ec82510e0e4c745c5904a8bd70c4412785eb0ce91cfe31b83128bd7093c18880770bd6076414a82e9045e399c366c3250d432d8c128933f0e7d140e31b830a86230c4428190d9214606147f88b31029a45f2281c3110d9a093c281823123610c46023807724264e34184c3090bf20c42127c07705d242548aa913b227e0c9414e86a11ed6099c127870927e62d8a5c5c0c702151a8684a9155034644ec14e832500ee0ba41ac86a10e7d2dce38493f306b10bc603482f08b3306ac2cc409b8102026a33fc6530cfd10d630e939a886710cc21a48f3810a34ba3f7c06326ed1fae211932c8fd3194c8f547e78c22486a3f2c05524691f8e32f923a8497066c12547dd833632623edc08111e51f4e32c93848f9719649d047c9806e48223e3c05504051f06329926a8f7f197c91c407580ba01d22d3c6550b4d168e32a85a28b4b19542d245a18caa16822cfc6550b3d132e32b84ca898f195c263453b8c1614ea29ec60b0a79025e0408096849b02141264171810605c21edc06307b50f6603183d88807021c20143d780c60f5a1efc06307bd0f7603183dc8433018410c410b80be042a083c05f020d042602f81088203017c0804401810e1002202c08708090b9630782e485c7183c17142e78c1e0b9a229c60d08a5115e306845688ab183422a44518c1a1142170c60f05c1094604282508c7f182431f467b8ca619ea193c659064d133632b84cc8993195c26447bd8cae47b2196c65906590cae32c832a8653196419446438c12190a227c60d089d19f6329867c849f0214127453f8c1614fa29bc60b0a6d14e6305853886bb019c1ae47b38fa61f1a396c7d30e591b6e3e986da8f3f1f4c3cf47978fc61f22387c7e30e1d1bae3f186ea8d2f1f2c34b475d8fb6509a3a4c7db0eb91cee3a4873a8e4f1d2439347158e921c52378c7490de11b7e3a486de8f2b1e5c3ca47838f2e1e0a3b8c7970ee11bbe3cb86ee8f5b1f043d947ab8f821eaa3d0c7c10f411a6e3f7869a8f4f1fbc3d647478fde1e9a2d7c7470b5d1eee3a387be8ef31d1c3bc478d8f1a1ef23c5c7bb0f151dde3dd87768d271f74349474d8fba1d32332c7eb0cc91f863f486648f931f8433247c38fce19923dbc7e50cc9179e3e485e68d371f0c2f345af8f6e16ba007c69b001d1a5e34b800e8d271a4c0074b63864a068c14e83589697031c02f92f29663011c8fe4b0d80d24eea584c60f276d2c0e314927c94f7196c9404a57811a4912526c08d2481285604692428c9b184432645458c26151210fc069043d089e0348226844701a4111422180d20882112c06904490986046826084b3023412c425b811a096a12fc08d04bd1a3632d868c8d17196c34546878cb61a1a19ec65f06791a1632d86848d13196c34444678c2a119a26ec65d09b9137e32e84de89c3197427044db8cba136a1f1c06b07c5046603381188a87184c2a145498c2615222a3c6130a8d11b630a846c88d3185423444658c2a1192235c61508d5192630886488c97184432543438cbe0d0a19fc65f067d0cee32f833a93ff022c8f2417d811605f20bdc08b02f50606045818089c71974271403187f600c2065c08d0195264e01b935892ab04dc9e749538c4e191a4a4c04d241d251603491de91cf00dc63e48e5806e31da46ac03718e9230601b8c70917f00dc63648a1806e31a2423c03718bd1ee601b8c5a8f1300dc62c4767806e31523afc03718911d4e01b8c448e5f00dc62046fd806e312a362c03718c9040e01b8c7a814f0ae405940778206029c8aa90b10dfa43ac36291810bd601dc0a0918a80ef011c03380768dfb1afc09e918a86ab019c023936c814f040c1aa80a70e5e428c7bc86fd22fa1c5c3a0c067035e04f408c472f8e5e1d043a2822f1cfa1d3e0c38e1c8e8b1b1c868472f8e5e1d0634890948e5f120c382822f0e2738dc0c48e1c8e0b3dac0c48fe2890706bc03381332599029e08180a7214645f437a90d9030a3fc409b818509063fc237ac1af027a073a053c355014e1b0633a913a881709d439183238f821c4a053c35502060c8c05386c10d221d143a0813708151b0684a90d1030a3f8c09b914a814f1bd40538691845e399a241c0cf0d21029e0ec8061010a0a5c033832504a21c143ee86c10e8a1d040678119045e06f4067804f03460a5c6378e7d1dfa02fc05384271de211f424180f508321cba3a2c185045e39f23a0c22f1c6d) (q (ReplayFast.packedGroup 6 0x492038c07705d601c40b78ebb017643541c8c39322d905be038816f072201248b64391a1aa314484d416f80e20eb48b6816f222608b48bc407185d601dc03880bb0722322483d439185d601c405a80bb013e0eb403b83911eaa322c2dc81d9064a0944383931d0ca23cb41158f5f171e3e022dcc38b1f0d0ff61c390e287230bac03880bb075a01dc1c88353045643121c8c071075a01dc11583930d31024e1c8867080e30bac1d6807700e2399c0498c412161024e3688f43016e41ec854816f211608b485e407185d60eb403b807107fa024c379804924561b221aec43708c9024e1fe86f306ba027c04e8c7b03b24144063809287fb0ff42dc838b0d933e0405b90e28b730e2436943fd98fa0e2c6464355a4563b52038c35501be0eb403b83fd18ea01c470e80491f0101c603b83ad05d60d5406f83fd00e216e476a809f01be0ff463a835d18e116e66248283009231bc20d867087fb16e41c98ed486ab0eb4175809f00ee07641aa86d307fa0c941288707263a194462c8c8d0cee1b221aac745072631c47c083551da931c60ec8c7103b23b7c72783250ca24f5c1284c719f024c34131824d0e0e462c6389050991b38dc0c28e7c98b340cc0c28f9a87fb400c0c290ea85d70bac8b682eb21360eb41fe80770456444c1a98f71030e0e4c86a46f98312061c7f4922b21a90ff61758ebb22da426c0248fe907fa06247b843fd80923fa4023921318b10bae1d6807707fa0bac6208c8d07160e1c37c4c918e420b92647c067037602ca646c22b070e1a661a9912485d70ff417583ad046642f2348c38d0ce10bae1fe83ad046608ac03b869105d6462c7c383930d310bae03b83ad07fa08ac11986910536076419282510e0e4c7432882eb0d871b4c3618c8d0df22e3e02a8b8e991b3d7c0c390c48d871b0c79642eb875a0a6c0ec832504a21c249f9807707fa08ac119869105d6322e1c98c448d230d4c89943fd875a01dc1fe86911881312e0c68f4298830e1c85446918d221bce1c38ed48d231a4462086f30122312a620c38924563102348cc8d0d22322c1ae86d2991706ec1558c8a8d231a447c08c4b8da601260248c4a8d230e1c647829b03b23124131824d0e0e4c743489050991f06640d09032991b06c415583891f02322e03284bc87fb0eb403b83fd2162399c644907b0da23d0c6459025031a0d747d74c8b8da23d0c644907b191606347d74c8b85de1b447a18c8920f60674645908b080e05348544c8b85360764134824d0e0e4c7408446d1991241ec14d81d9261a098c1268707263a322c368902499170184177824b1f5e31ec8544c89872642a21fec3ad00ee0ff43a28c74990f139c3db4c7581220a6c0ec81870da639f4875832504a21c1c98e865106ba40ca3a2c091053607640c485b91dbe1c4c351c32504a21c249f982ea8b7316e480180490d4516e614d81d9064a094438493f307260bac7fd40938b72024c12643fd80ee0eb414d81d9010a01843a283fd18ee31d476f8e1d064a02241288707267e4c749cf86511c9e019c641c0b3037a3bf421585cb1e0131d614d81d918fa31d263dc06518f531f6023920298f7053495c43fd8e8a0eb414d81d918f63b7c70e832501120944383931d0ca2393c03383fc98f70eb414d81d900ee019463d8f87064a0944383931d0ca23cb40d7813b0166203c1c8833e98f702240328b31039a02ca3a2c3ad0536076403b874518f63b7c70e8e7d064a31240c28251050638dc383833f263a276c3288e4f026e3b5263dc29b03b231ec63acc751f0d31ee162930c98ef068c0cc90ea98eb1b4c192835d04a23cb43838c71a63a1942624d30d25a639f40278c488e8b01dc16183931f024c3476a43ad8e8a42547b58077030e0eb486842eb87262d8c174848305d51d1603b824f1d4e0d4c883823922c91c168a5839300ed0eb61c9914a849f4254127874524561c12127d095049e43441d6914a98ab0d940594c3d855606fc0594c39837e029a38bc3a107ad0eb603292b9029a06147f1407780ee0eb48be46fb8376019c05346c1a3ae10ac8e943ad875a30e403bc0770d821bec8518f7907121c5a37dc6c1075a30f462a86fa98db0b3c1934c558462315262dc4f708cd31560c38f8c987b01dc62d8077187a0e2486a4c35a5f21a821d6d095075a44ea360cc550d8244fc61a8ec698d300b41044c65a43e0822007d35f244a003a61ac23323111b0662a8c350d8131660c290d4986b315461a8c5898c70a143384c5fa6aa1f7a62dc38920f5315662a804700ee316c84d838921aa47f40a68c5098b7011c1498c5903b2316c25d907b23fa046c0a681411f5e024c81280c3049a066c2dc4c5b98b230f41188b31029a06148094c59875a425262ad0a31662054c0a690d9030a3fc2628c1851fd1312e0a691fc9893061471b4c3d875a30f403b4c459f0231060c48ffa987b08c487c8389187308c48d04c37803e080a61ac22f04623bfa619c4f70ce130c690f820a980f1a6c38e4719a3aa15448e346c7a34215448ca46b78c5e1a12350c1a10d23031c9af4675a44614f21d6c67521a20eb48a586c70d222cc234ec3a707a11a4608d8199028241040638691028e441a348c29304ca07542dc824c875b1a4475343ab875a0eac30346918476459233ad14b071201da2f5c2e105ea0c46394871c849f) (ReplayFast.packedGroup 6 0x242e4858435131618644ae84a324bd32362d587df0f4e168a645c113191318dc2494c838c6e0c3263ac43708d1217e3e187ad0b491d3e21b84668d771d3c35d84f112551aee63a894708721d3c27284351316186435d863f24be125423283c9121616144b946bb8e9e31d44a386150cba13943318087010202143e7870f0e661ebc33886bb10be09d40f8897f0d2a16944b98c7b8a3631de1e4854698eb13ac3a74c718e6a492c9e24c6f8c2a19c262cc63702260c323a7c74f12b9312e37787e08e9f037c041808103261bb43e88c4b0e9d314631b811309621232625c4a312153126293802e988b13ec2654c418106021c2168439099a251a4ffc7710fae497a470c083010e166445dc42f11231dfc3f7c76d08a11d3e21a898b0e8b186492f47198a4e149401747098872136a382c43f09b910d621a895c8d77020c04283470d751be616280b28dcb0d1c338459989d21662370c5c701651b0e07581928d831eb43e144358d86198c37086c10e721e0c04086ef010606440e3882d03861cd4396924b0cde198437c834b06ce0db447088bb0dca0b5442f82c9073a0c6c4488987086a0b8430e927e8df31b8436186630c5e020c043868909f21c12360c6e10d86198c3178083010e1b0434484f90df21ba43bd8705899613d44a346f98cc6020c0408193112203ac27b892a8dc31b0c37c86e112e51be630986e52462217a379d3550dd11b9636185ab12fd1b862d4897e8d8713bc361897f0caa18bc04380850cca1f7c39d87a70b4616c436086868da31f7c167935506591b3631786c986ce141c34446c7a6fe18f2361c60f11211b06041808506960cac1b388e08d77238444886a3859e0cb234cc2b303be096a34ac087010a16e2328c1f904e9179e9bf925e8b8303ac44845b98a3e16922ccc42f099913fe15883372765130600a8202897713d427043fd8aba1eac2f3435f864a0d7a1d8c05504110eb61d881a107590ec61d89023035242d21d8c1a7034606ac81343ad834a068c82c4391836602ca1acc61304110d562188358858705ac03a4251803a05f2127c43f09b507160da80d702f5066626a89fe82df18bc34341258c0e487c0178525041501ee0d382ef020101de0d6817a80e301dc038807b2276049475d839121aa04a4091916d1fd241241158b8f2225049684d812521aa046c03292b90dc9049684d916d09761be47b8407b80e201ec037807b00e2046c092816f1cce41ec03280b725723d0a0b7c12500f601c40b781991daa194403841998092071473e416f8b323232092c24f00ee0e4c1aa407b82de0a6c0ec8061010a01c403b819900f6049483d8129025a048c8548faf217240944aa8479216242ec0ce847d216e109c9e892c10e161e3412882c306a2172c85f85570b810b0e14d87ef0b9642fa092c07b033205bc14d81d900c20214038811b00ee0b0c09283ad0762033c4aa81bb0232467c87186a305d211f40cf9195084e4f4496086c704310ec61d881230466419a1d8c23321f10eb635d83fc824b01dc038816f033201ec2608125046646c2092c2c3075a07041d8812d18ee0764030812509fe11f42e585b90856109c8e545b9a39210a48ec44ff8b961b021d6cc77006e0a6c0ec8061010a046c1d680cf02320ba431b83b1025a13fc09293d11b9246b43858473049a08ac131912b243e1f1a27fc4ff235a46bc23e842723550ec663b81d900c243ac87b812508561b0a1d6cc7703b201841d681250762048c34c43b1864a0a6c0ec8061010a40cc1d890f6898301ec63b807700e205bc0cc82c303b2018426081bd075a049434a85b889830a6c0ec811b0982033c08c847905d2121c364812d235a0c94128870726ea1c6410c46c998ee076403090eb21e2049421486c38b9643ea260cc7703b201841d6812509821a56096812320c611d482f84290d2913060ec829b064a094438493f32066031c17784c106be12e4339850e8d77255423c86a3a1c604b48ce43fd87fa048c1c390508acb157c2b286068b73076414d832504a21c1c98e85b9206513fe14d81d90d990eb6875812320ad0b0e14d81d900c21b0c351811b070e31dc35d8325024a0b0c12881bd0e124fcc1ad84ff0b960eb2361cffb0252438a27fc0c50252130427f90f68d77400c09490ea8587019c19282510e124fcc5b182e90232008c00a86e101660b0c96946a38d4640cc0948f9a8d47047c0918fc480f701dc644807702de01ec0384699a0ca10ac34ac5cb20d119de29686068b73031c177810a875b400c80a9011034610ac092407b87160e4c8c5811b03b20a6c19282510e124fcc0d183590d7e01ea0ccc16f00e201dc1d685b91cce39f46468ed51cce19dc14d819903b2018408d8325024a1a541288e4f0e0e1c249ba93f30e9e076414d80cf0d32019c0448c828d3302c415681191e020ba410c85bb06bd19de1c38ede8b7301c42dc865182364d822dcc59920f63ebc08e9025215219dc62545998236019495c86d28763031c177859909810eb603b816f05360764127922b1cce0e2c3518ede849f01dc1c98ed500ee0e4c854807700e20e4c35d8c4482df01c403b9095049e3a9c02e870521a202ec094812d0246452c7f191612082255423c915522c605bc213847d22b50bae1d983b10c0d05be8688199024a075488383530d850496042829d064a))) (q (ReplayFast.packedGroup 6 0x3ac39592710e660b84194832702da09ac42b84f310a9357e42085ab112d357607484731a6a34fc07f838707160b5404780891a5e362c4ff872b02da1b4c39983270b2a34c4279894c9a7f19bc044808d1af24c1c4224d35804602a408c8d351a7319bc09b8483072d34d60118cc90e823496044808b1a4934be30e82f69a5b19646884cc98112022c3fdccc90ff51c0e07f8d8281d311cc01180a9023203a409c81450e0604fc6c64d2b85aa0b3c438470381d211fc23c84951ad611cc07f88b305aa27fc1a583510d12255a074cd6b08e603fc69f874f01d222cc16a8703069635744ffc61d1b0d1c0e6b588b30e9e27fc4a08d5d1a3a1c0c6af4d1d811202341928f7303123faa4ffc08913fe357480281891f1133266958fbf03123d3a4ffc08b1aba42ca352c6a50fe51fee696907481d3008c69f874f08e6022404580e90e821fec6938d1c8ff7008c3a787411b12187416a816d01fe35fc381c08b00461c0c3a080a90e9e046408d808f011201fc1a58351069a0d3c69c849909461fec49e862f0d12121c73090a91e763e9c8538035016a01d421092b291b30d2c46c40e99a7e1d3c23980e91a4e05b46af40e98152008c3a78119023603fc0558089004a022c6c68141043e05b46af80e91246221c24e80eb1e1a389c1888fa1006602d403a834f1b9903a60b68d5f0116187416a874f01fe36141a5835113fe1fec43f893d0c5e1a2424384a301d234d20e4c7271a5d03a6047808900fe023404580e901c235d47988f431e6a382c79b8f41039233226bac08f00fe0234045818d20e241ec72b906f20f202d4664c07503b20e946644d5f8112022c6af8fb093ff12644ff8d749b1b05b46c5c089011641cc79d818d1f4d36260458923110e05b40758fa69b0f0bdc92f86a98d521f626c2c61d05aa360e0b68d7f86521a9439a4d7589ce0224045842f093211446afd07d031a3d1269fc0a9004611cc08c80ff01be04dc2418d5f069634fc6ba88b71afb128c4544d758622221c25188789ae7008c00980fa9abf008c0548119026e35ac2398d5f11b2250425188fe9abf35d4239816d1abe037c6b94d5f804602a408c8135090604dc239811b1abd35e62d588c49aeb11cc275816d0152008c08c8137090611cc16a8d75026a037c30486590236004c1a480fb086e11946af92210116023484c80891e76004c012884104d2421c1e4820a9abf022c46c8d5f1cc20fdc8564d758906008c0548119026e0e5a6b9c6090cb221c42758d71859e48826b7c0230026185407d4d6d89f613226b5c08f0116358621f84e09abf0224046808b20e63cec84c8e61016e09b4358c03300ea1ac43ed43118c3a0b54171831105ed357648f8499128134c6498849912c5349e4578499116d2366046808b215645bc192918c88e7229401180a90232023c0458d311a6e23c430e8d27092a11cc23c84b109c6236c46988d909de10bc92f87cf0ed611446adc0eb10e934f63d987f29a4f02a401181191a6234f46934d5586920b241ce4d51893210bc3f7c7ef0f6d353e4bf844e9a4f236c69b88f11a4e34fa6a3c2030a9134fe044808b21563e0c0c390e49a7b02a401181191a6234dc478848311b6349c69cc0890116347269bc6290966192a698c02301520464698831b11e134c6452861d10ea0b3401180a9023204dc0a0813d01560094045821f1a6e34e469881891cae41bc119907e9a6338a41718d311f6d34e60448e0d1e9208cc7ac4d3790ea022469b8185030e0b8c7038d311e2534de43a8089011634dc0c68f351c1608cc7a34d37811634d671382e31f4634c639382331a5f1f6431f4d2d9f52063479e4d2b830a061c78d4d2983123d5a693c4a3119934968528f7d03123fd2690cf7d030e437268ecffd215606247c14d1b855e07941104101a7ea4ac40804d198552341a689c60f24e21e5c13882e69a2316ac12387df26aa0c9a684c1eb03da181a683c1dd0441340e21283a50aae0f7a67cc4f50e0933de11d915099e702e405f8e0c99e306dc19b817a99db187c33e4ceb836202ca674c2a704ee077c12c47ed8fda1f32673d1ef0c7d33860338ce099cb147c29e42c385860f5a671cf23024e3c2a670c06b0915337e261840099bb015407c4cd98f2a1f8266bc08d056202ca66ac40d1e41333e15a821e9997030c0638f0c99931a4c3574cc380be4b7265ec059005d32e60ea8269195d32de29486350c0d32d60cd931b021132b627685130f221e4c3b587d108ae11441f385d70c7932a62d08ca78696091419d4ca586c20b5c19d4c4186a247848f49264930f479c33d495d8a3a14e2495c7950fe920b62c3863c8b8318ac32440fd81a205ea07bc0fd002a03da21acca7125631044ae8ca5010602042e08435130e32a40e3882c99531bc43cc8495194a1462653c435130e12bc6204ca589de2572416c4b310593286332873b0655327e21c8464993b0ebc1f14c998de2064a64bc60f0f85310621a87e7130d262e166872705c125fe3b887e092e713ec2738514921713cc21c8466886b10d43e7890a886b10d44b987af12fe1a562d48694928f1dac3ce85370bc2113a21ac43512b91aee21c846a886b242c3e7877d0d7610d449586eb09da020c04085c18b82064a21ac4351316020c0438c97188231144a384f31929325e27284e7128e10e464ac3c908d5) (q (ReplayFast.packedGroup 6 0x32aa441c0ab004a087c044808d110632646928e9b1ec608d489b8393030e4322692c089011a08ac6d68e130726061c7384c998026484c0248cf491070234045908d045a4282438c87101d202ac012821f048e220c1c38393118a34ac24184f71ae524f664c86648907022404584831991220e12388710cde02ac012821f04c602a4441839906fe34c46d18d250f8e231449e82171302170c2e64d31848e34ae27a8d749107098c0448013004a0e2444183251b32080c6ce488384c6004c0128d2a90e303a440f84731b42004c01288830726484c4388daf1b4634941ac8d309b5f02ac012821f011a022c8469097045e39726d6c22b04523ac26ccc26904ca3dda698c38f0ce121c61c783890156009410f88711a623662438c6590c1222dc6bc887109de07dc6d4c721161136661318013004a080c0468d991b0a369e3098670910703a46d088829a63091c69881f7112d34c64628d750c3a21d4698925f112e32163e792711611220e4418c849a57368c1018d2491070224046808b071a369c4418d2b1b470224045826904ca3ce2441c38102da220c6d18cf49b4f0e041c68263002600941018d2502da32ac4418da3864a33226cecf5d04ce4462441c26300260094101838d070202ac10f8d73009221d44598d9d110536160fb81f9111934ee28f8538929b25341238cf5811a361467a818703123ee267acd850112023478a81851e9532ae044808d1eb6061c8614c85811e004c0468025011619c42f78d6f06b213846428883129a07dc1238d3a990b0224045816d190a32ac0c68cf49b4302ac054808f0cb60dfc0064d9d811a07dc6928d99064a4414747822f22313666888903905de43fa690c49b1a3b10bc228481f903e229625787e690eb023c04584f31a41207e011831b002603cc40c881f114a202443888af059e0b8c39286dd107a02ac012821f1a3a22da41ec0a9039d206641e880301d6206241ec0e501c621fa40fc81f00460c6c00980f30156009410f80e90152073c18d8819002647f441e81c7124520f67db8e291f260bbc1178fbf070e3eea40fc31b103e21d416682e30e4a1b7440788db0936071c09880731199207e011831b002603cc0558025043e47f407480a90112022c41e881f039e365c6cc816d1c4e048c7d04d99928223fc0e380731c51365e7c88f0b030e3e4a40fc2d50116200c40f82e302da1c747c88fa326aa0bbc194483d8636008c00980f30152073c41e8d5d015602a41bf8d9912dd20f616a80ab004a087c0548d9705c61c9436e8d1d1aba0dfc41e8d9986a2332268ec49b038e04c468e8fb69b2f004c8fe8803038e349e7db8e291a3b08cc7e5447381d223c4465847302da254469384f3126e227416a808f011603ac171871d23ce357421f899b09c60d4468e4d2791e203a4239816d1a4d364e2288d9185c6363639387729a573cdc13790969a4b0224046808b1e66420c13390849a4310e427044739a4211cc44e81f70fa5348623988cb015600940458d21043e1cc40fb889c9a43098c688c013004a080a239c8cb10d211cc1a8899b1a22363267ec089011a0a32398d08105de407a381c2ef1c7e08ac80f4483927a0bbc7c8901d031a3caa239c3490112023444e87d303e20a32074c0ab01520224011808d023211cc074873109060dfc6ae8703070e0c6c44e895102da1f4c0f881f7051221a2381c0ab015211cc074873109060dfc0118d5d0c5e046469b88cb12a20b54275816d06521ce43c187030bae188c264898909f2170c342470388e61cc407480a90046046469b88cb05aa02ac241837f1aba1c0c4a84483804602a408c8cfd0112022c69290a509063482693cd6b12a1347627c87c099fb04f409b8cc8927b0224045906f1f46063479a4731869603a42398023015204643988479096611fc3448d1c8e6311cc0548023023203a4693893d02da0d2c39888cb06a2266c3178d2b0d0d317e32c808d01160cb467e8c5e9b1b0d240448013011a00949188d8986b20a32695c5b111960b540558089011a009453d8227131226442908d2b1a7221a46c3c349051534e62d58247065a16843d687369a57023404582c91a56085c8464d2b90d2091c4c84d27804602a408c808f011610fc6ae84e308f21cc468ec8cb06a2266a49ec9510e8312cc398c31b0c9d0c463e187a10a6d03a669384730152008c07483110696139433781191a7234ac398893d1a3a0d444358741011a022c84c813d1b0924f6047808b02da24f268ec6090cb221146bc86650e760cb43a0c2471a391cc6011862f06961a1c39887410b960e526c2c089011a022c79b9071031a3e926c1c7ad0b41349e68880e89a3b23141a88994927b255c49e8d1d087e11e4271495792ae0d44459493d89e6349c1a8896f093224f26bfc5230c0d34d6009802504111b0636085a09a5f1aa431f4d118cde3286044808d260d0c4607484e50cde18242398659004602a408c80ff015634d41bf8d5d062204dc241839d059234440b68d85118a21146bc8ca09a231964459894d10ae0b546884311815202ac23980e91a6a0dfc1888d2e9aeb05b44a64d2f9a56357427280ff0c1219643cb86650e561cec194816d1a5e22ca650c24719413576047808b087e141c2714d3f8cb21e5a188c47301d219bc07f8089011a34fc16a861d1aba0a2c6af831105ee) (ReplayFast.packedGroup 6 0x21dc484890f059a085c31185211e7241148a1855d023e08d442287a89e7302b40348067047640f409181cf1e013b2e6f385cd0b8618440348065003a004479e8f39114e21dc76584af11f203e40738e2c9e7b02b403480650022007c7668f071d5a1a0c1148e9904060d240e783989e7301ac03480650022007c2c188b91d963a74752823707ce3a1c7518203082e48c2765c06700ca08c47658e470d060bbc7604e059c0a2012799c21710553816408865b0c2201ac03480651bce17342e1882b042e160c8a1915f1d5a08d41f484af1c0a456420b86709e6337bc4134f2d84623a2a795ce6f046239ca780c2330476432a763c3450731381600e801101f2019400f8349040638046d8cdaf1b6138067e98fd9047638aa693c06900ca349a6ffcff31c5e08cc7ed4df99b1a4f126fbd269089d37d6035806700ca413c769812321c137ce31286489be308bc11591169bdf01ac0348deb8a4615ca6f4c01f0411379e2e592570c4a0e1c3244d898cda36226f2c63705d5377e130825b05ae376e1a3833c9bb30e841f283d69ba7436c11790d29b9f18c434344d589aa4a2a6e6c1e7043d372e20185bd0f1a1d926e4c4c302e12e2e0d08b8a9b8f0a6c10c4dc5849a1c343dd85bc9b871f0c3d6859e8f031eb43c04dbd8f4e1c72652c345194936de6db8db981c603ac4f94db7937203945664db1902a03ac4004daf81ca038c43d4dad80d2088401280b29b531f3c3ce85369b4313ac32b82d502da49426c9c65f068a19c26c5c5c30c5a1a126bec61b0c7935e621b8d758c6e181a6b9c5e305c935be1dd8d5f8a3e14da6aec1130c6e34aa6a3c5d70bb2364a696c63106da1a22695c43f09b632742494c998362335a62fc6190c7911262f084490a792c0e291854294f718dc24444c789ce13ec26349578c1e36a24a6ce9f228e0fa48a4491fa272452c2cd91529223085c8a848b39942081a441c6270c91211693882e48edf1edc92582e08a2f12d43254207840e145c47886091096220c64c47698c12128c27785e68e0745c47c2826722fd145e239834f8c521922103c51705aa0d3c381820712d2264443a895109ce21a42d5824710ea25440b68c5e840f0d3c38189690a2e11cc49b88b309da21a416a8915092e081c4c8824710e2266c42287690ede4d542908327131223661a588b78c5a29ea422c013004a113c1dc8d468edf21c44cd82470c1a0b5432c876f0ed21eb49aa869b108a0c9c30b884186961a1a103c915126e21a40138013004a25f41e8820707762102422c5b1048e16ac43888450b4122ce047808b085a10bc25d895090e313b4306885b85aa215e1a88d2c908b14844cd85c3131121060fc9122903f07e429f470388e62c0c23980a90046004c3818d37039e03d46c5816d0152008c0098857160634dc0e780f5129920260558731804a087a28bc34f08e6232c28b88b30e0711cc05580a91ad6357469b866f06fe073c1cb459199b2145228bc8b70152008c009808b02da2c0c69b88af1012073c07a81c701ca3e821a7c34f116e03a42398591069e145c43a89410c1202ac044808d004a022c275816d05aa196484c8f3b204209b4332873b06520bbc10f90908a2f16441a7851712460b542d5824709e2317c0b686091a5a0d444b78d5d1281145e1a7896289071dc4227434f8b2211cc046808b0e060d3c4578875116605b46be84830962427412388c4890702a4045848310110d3e381859108e603a430484ef0cb20d3c2d687970f9e47ec332873b05aa187428b88750e6220cc6ba83290962236425189108e6319642d687df0f4e0b54123851f1a5a317c2d0834b02da16c40b789568a2f19642d687df011e022c49882470a3e317c34d816d085a12ec48f434f8c3a13bc3048659011e022403f808d01161cc43f087970f2a1f3c8fd925f0946244416a84ef048e34b484c90471ede45b41a7834d012a061c96f84230a2d1cc604780890b5625dc49884f70792107a381c59108e613bc24c87030ee2111c32c80890046004c39880eb01f611442eb925f1e32344c3e74731893213bc30486590e620234462824722e2162c4544731a3c21f3c6af87968e07182432c87d70fc247846bc459188e62114381885509e20b5430e86590b22216a2c9cfbd1f4e061c78c45918c12023c046849924be1f3c3cb87310f8a21942c8859322d91cc6047808b085a10bc25d88568e0711cc055802510ea215c10f884501d202ac054808f011a022c0b6909921524084848821705de2184852837f0b8642bc2cd88648907073c0e3907288e73684074881f08e621c46958ca1108a0b540558013004a022c10f8d6f1b5e36b41c0838f0406210424180df009235cc17188750e3a215c9aa816d06521cc4381908f046a396a6d6c2d510b618746378855093236b26d7c2d50c3a36bc27b88549b5f36b424c885a9b5b21040758da385c6367639387d924bd35be0558025043e32844228387071a0e4c2418d6f186635ca664c0890026023401282090519120e67a8cc9064a120a6ccc5391a631e843914d2b90e2212c650c3491941349616680e305c532ae16682e290e3207c23988711106182464cc8db09de32643e787970caa23aa64cd1e31199220e2d588ea90e321c401282630026080c44180ab004a087c04690ff1932443411891149933022c04690830726)))) (q (q (ReplayFast.packedGroup 6 0x38b471d806b1c6a1fd40108011096211dc71e83e70aa238cc1e88def1e613c263aa9333244a4cdc002935e9bcf019425b84f71f0610dc235840d1c6e01940348e2d00d638d471e8fa90aa225c44c24cad996a058c0358065195a3b4c2318ef2996b1fd40b180ad00d601a40338065092a128c24b8cb5126626142458f5d1b2e143c31b890b118e32b410b8ea4995b058c3fa8de7195a125425183eb092e32d449989851b2e226431b88c705ce085c391870104813c0e2d8806b00d215342b8858b13093bee78483e71ddd32b67b5816300ca32b47d38ed8995b058c3fa806900ca05447818ea91fc20f9c2a88eeb081a3bec7d48985195a25c41e489289fc3058c0328f049f8b147c2d485389f4f01940b18ed700d23a7c3fa802100220f9c2a88ed108c20f447c08f31930a32b44944e05906a497c93c86430c2e20ac2c28f309bcf058c3fa806900ca379c2e585bb07d60f9c1168e049eb7148c2a24e0580d201947548e9f1ee23a8a6f3c06900ca17346f38e9f045a3b626f3cf5b0fea379c0a884b70c2a117c34849718afe16144b84de780ca0e346f3867118f20fac6394de7803a004427b80fa9bc318042fa848e8b77379c756446382a23daa1eac51d0a6d058e7d381630fea0f542318575103616ec65ac4a3092e24cc3198d9690370fa41f691bf23b610347d491d48aeb118c034806b0ae21fd47b8857507d245642e5822f230515d6034806b0ae2457c2e5822f230d118e03587f500ce0fdc1fa83ef08c616ec7b88151236e416c23b81231bde15d22ddc06b239a243c319882e88c701ac40d43d59f4e058c03583d508c60fdc1fa85bb1037206c7f190f290371fd40358f7102a222e487645bb87ea1fd4035806710363dc40a8905b024616ea40dc3f700d601a4119915c8b7720d42bf882a88c71fd4056806b003a47446f685bb092a128c24b83f3126646e47ae845b08c6103428784bb0fd3364c0bd45bb80d6019c830806922be47443fa805b239e054445c90f50176048c41588350ff235f430d87cd0fae479c3ca851309ce206c283883b24ea19ec2dd8cb487ab3e9c0b187f500d2019c02d83e907de0fb47e28fe1237e45646f091c302a222e487780bb0246381441a87f90aae0f5465a91c523521fa4341883a9fc30fb41f78fa702c61fd47b88fe121fa3f8e0a488b89fc30fb43fa81631f4e3dc41f784191f1e02d420691d50842021c20b8dfb00d245a403383e91f8a3d6c02d8123196a3de48d94e059c0a26127e2d06b1ee241727d3c7f500d23e9c1f483ef07da3f9c80c900b081a404c21083a51f523f1480d82a30aae372c4c2858d0b2e32b432189290f9e0f243ce853712e13f160348fe71f7b172c1178ff29f7349c41734fa9874a1084056854b121e143c25c8f6f07bd3e9e0358fa580d23f84119900e8aeb20d42c288268ae315d42fa85709f3313dc3a7416380d6058c7c8cff91beb0fbc7ff416382c637d40a588b89beb01ac7cc83f707da46620b1c7f500ce058c08d84a51bea0fa47c884b71f371184826812321bd3e46829812321c9058e3fa806b00ce01947c88163106a128c7ccd19707de468a7c8c7f500d63e4425b84611f2538163218e050fad3e4e7c983f507d246627c9d19107de464a7c8c4b11ea53e260358069229208cc8cc4f53803a004407d4f419e8241e40c48f529e8306340c28f409f0f01ac0339031023e3f0a7c1c437192b13dc64a4f818c6637ba7bec6190cf53de61c08670996b0bbc1508cb49eef06147324f7382ae073a7b8c15108c212da487c62d121d3dbe9b284009ed7007400880f29ec70e942004251815a09427afc18d1cdd3d763178d969eb702b4032865b0cba143c4724f598f9e3d5e93882e09eab07ec5844f4f85de4c627a5cf471c52381c0c38e269e8f3d1c70681891cad3d1e0c681851c1514fe0fe85ad0a7d207e2d6881e9e8703ac47c484580ce0194422467f89ce19fa79ec6ad25ca0f5a799c62b1d9b0c5c3244ec9845208ac7644e759a620b82417c0ad00d6019c417850e8feb1fd43f34daf8c52365e0358067086e123a693c1231e662012417c43f091d1fd603380650fea046c25788b9105e3ce4422c8451a4e38c40338065023a3922693c067108a019473a4845908a048c0948f98908b3ef408f902c905f1fd408d8845105e3b3445c84af00d2019c6d78d270252047c81b82332051349e42287f5015a20bc2578ecd023622e479c8daf00ce00740088349068a05ec9698d270246365a6d7c11b1e7201946d78e3d00ca01a4716838d046238ba79cc01d002203e2766c0ad0a1e1844765c65d24b920be257882e917302b40e7482f8c5219243fa862900d6019c249860100d215cc45c882f0236007400880f91d963ce408f81231f913b2e03380651ca63b3474048b9905e046c0358065003a00441c4831701f23cf477a8f071d9622e279ec06b1e72047c8039019201a0bbc45cc55111713ce6033823320d93b3608e8e3a9d97019c0328e5305de3b8a417c11b00d2019c032801d00223aac821811f01f23f923fac4b30fe91e3e4c3878e8feb0d3c422883b1042191424a8317100a188441787f50cf520be03580690b6215d441585b3105d1fd63fa8e058f2a13bc2894de784523b32487c06b00d2170c2ba48459be612cc18b806900ce38146f385cd0b62170c7658073114e) (q (ReplayFast.packedGroup 6 0x387a10ac295042702fc661421180ca31cc0348ea911aa025c07a8389071e3b8445c867105de0c5427b88ab01d621b204bc09701ea046c06f88b91089025e13f8065012e08444c3409781ea019403382111c92030c0348e9f18c201f413f84191c2e00ec20684171daa0e9404b86cf00f6084c76781a11cc20cbc3384097810201a40328e9f015e016c00f86b90d26389c0e98eb31d1a096c1318277012e02e475f42138422019407a80670fd23922108c27f00d60fbc10880b51f2610647c2421180d63e4c13f83ef042210348d0421184fe0fbc07a806922a208bc8bf806720aa030c01a805b010e10841d282110d9e01ec8c7838b21ce092c0cd8e1b042a4cda108c06720aa01a48a8805b0d26084c10893190336069c873838b231d233e0cd87e981864d7a1aac1a926bd09fe03588cf04fe3e4c07a806b04fe36d4056801d082e10647bf81890fd2429a13fc27f119e01ac1c98c3706aa46141fb918686ab30dc467806b00d20d541fb822f22bd30de48e827e86ab01ac034822f22b90a161fa8dd684ff233c07a806b04fe438461b90d706aa01ac14290f486ab01ac0339031018601a486780df1f0e02b400e8f4102f60c7c1c390e9034e0a84177807b06aa1b5261bc8cf04fe01ac034822f219d0a161fa841921d909fe46780f5015a01ac00e827f186e326c14284f502fa3d0270dd31d0186092c1098696993701ac0c68c9a986f01ac20c841b050a375c1fa8dec850b01ac70d427f850a03d4035806904fe06347b4427f919e01ac7c4822f045608cc61b918704fe44c261bc66f0cda01ac03288bf186e1a4488d4285919e0a1407a4c37802230da0e5c0bb0395386e03288bf0ce10a1600892d3030a02b40358069003a0a141a3817b211208ac84948cf80ca01ac07a8ed3119e39ec0c68e1b00ca01ac00892d304c6392c7198eb89c97019403580671c9a066c061811d26be1b3c99f80691d4a02b400e829b03b232bc18f817b1eed38ce00892d300d201ac0328ea51c6609e474882291d8938ce00893b89c4f02140ec8692919f01ac03288cf1de624760ab88b8919f02b44678497093a24740e7831b12c92476032806b00ce3934090849501be057441048cf80ca01ac06f80ad003a389c467817d1cc9233e032806b01be389c7198e1b092a31ac45f801125a6106c7cc891d02da1b944674e3380ca01ac12881891cc9389e24a806b00ce242c24584f90fea248649084a312650cbe056801d065e05ea231c60108d5058e2d585e681eb01ac0328feb01ea058c713846300d201947258e331d463bb40a882311d86172c79c8efb095e3c0a725c065003a00441f393911c7938de25b8e3589ee10dc2354e2782c603d40358065130e3b4a231c4631c6937d603580690c6615ca6f3c29505363ac2229ce4b07ce39520b1c45307ea058c07a8feb00d63e4c0358463201d340e137809688a701ac07a816323223fac231900882c703d40358f931fd603d41f483ef02c60544805416381ea0fa41f78f6b201503d66fa8feb003a004407a816308a6389c1f78e27084e01a40338fe71f3e103420c81a920263c9c71b8d031bcd38de05a808700d23f9c057805b003e1d4499986b9266e1f6c14d826304b63fba713c065084e02b4034805b003a38b42068e37074a38f42a887eb0ea24d1c20084b9098605f47134f9180d6019c30085f50925114e6fa8feb08a601940358fa51c6937d60358f911bea3fca784c72705cd37d60b18df500ca103476a8ed9074a01940348e9f084e02b402d801d0aa21fac3a89347080212e4261817d1cc137d60b184271f221064034806707de37d482a91511f0a06a405a8f09045e45fa784c06922a2019c82a840d2342016c2e591a51e720a8c681811b1e113e460328feb00d611847c88e309fe73d4c7fc4ff18bf2124a7f5c1631fd313e46704fe58c7e3f8e93982e29dcf0fac1f88ee69f7b3ef48da83f723713ef61f983f5239d3e6e1f483ef07da46fa7aec22b22d13bde4b58ddc9da31fb43fb4d9d9dee0f947764d1d8c4a191a65ac065116a211a656c1c9195525ae01080110c2a184c1e845b58b6a1ee245ac06900ca00849528885806223022bac4e91a3911de6ce93c488a711840a88f3881eb11840a880f482c732b40b180670fea25947de88b5092a11dc4ad857f0c3618f43e792710ed615d41f4896b08a612dc41088b91f35114e24a84b11242114c2f282e3110915d60b1847712b61fd44b2857f116a32b403284631db111de45a8fbd02c632b42ba87f500ca11dc23189879db20f9c768447792ca01947b884771db115d60358021002215d47c984611f020f424b5c151196922d645a8fe28ab31fd44b285590aae18f47ae87cd130e25aa7f1cf5319593f861f783e9237d3ef66568f531f7a22d40b184b119693ef665688b500d601942318ed2916b22d44acc4f706b922d66568f5302c632b43fa896508c20f244ac858511693eb62ec82e2916b058c3fa89651eba365c442896b0c6e1fdc45a8fa78f9e3cc69388caa9bdf3eb47e181871e3d32b60b18cad00d6403c3fa896508ef15fc23b4cad82c601a465683e907de402c7f39019081a404c7d4895b0aae379e7de901a996b01cc4104cad8fea01940348e2d02c6259471e855108ef16144ad8f8112b1058e03281630fea32d46568e3b1c72379c0328e3900d2) (ReplayFast.packedGroup 6 0x145e18d851691c313a447047db816a1f6a3dfc3450f7d0a06041865d010e343491b8d0b010a33fc9c18cfb050234542fd85f31b8d32d632e865f030200ac95192c3036e003200fc65f003e02bc130801d015a4a34985806700ca1d7c37e80c700d622fc010865d258623042108cb500d21e2414a865b034200349a2934b26c60dfa26ac1b909a936be2578dae833306e40cc4e058bc213326fac4dd0c0a48ca6ebc083010a1a8a6e5c2b30165371e2ab8577086936c632987c29b5317e419d4d2983fa09d2679c7d10c7d33c60ee821e99b30b5c1854c9b86da373a637c57d03f216b44ae4c4f85520892161c57d03f216b4120895d0f3a1bfa003c029002a0822000d3030002001c1614c4d83ba088a61bc6030ae50f6e1d083da949b06fc341850e930f07646e349718c5e10fc283848892d7141c382495b80aa03ea197c32f1a5241f248ecabf01d62e6a45cce831c46063471e44d581b61352053c065014d22ae0a18b30911f10e426e4827837203f23fec4eb24ed1fe630383ab08a714ac01742a38c324a5433d428386fe09fe1a29232849707945264213803203ca108c6330ad903d61548220812f186c28e8da90c7d016e03380f504fe016c04b821107da0fbc835421180ce019406f824b1ca1025e033806500b6025c13f80ad0422084c7b98e4084270fbc033891d206d084602d827f01ea084402d80f500ce0194109805b04fe0194033841908a5084e0c68e0884230fbc1f48067031a417403384191e5d016e1088097123a016c07a8283023e1fe413f83ef07d2084c10880c301be01a471a84b70fea43bc8ac81a9084e02ec1178cc323060a8c2e591c4850703d413f80970422016c1098283023a037c71b84af0fea13e47c88df50ff90a0e109805b042203d441384b70fea0a0c27c8f90904f037c71a482189ee11aa141c065095e37d440a882b0a86209c1dd857b1dd90856274842f089d084e02d8211012e09fc07a806900ca084c10a811f05062084257888f117239bc2a88985079225c2447c11f10421164035806700ca18cc24988b9081a3ea473e4821804200441e88f810ffb01a403282830ffa154448e8e6e8ffb24a4073888e8507019448e8e82842b084410a84af012e084410a864504260ee402d849500d6019c40a88210fea13b427c8493085a113c3b587910a31085602d8213042212544108e050fae1e5413b42138772016c108849501ea037c032811d042612dc41a8e0508ba1f3c3ce8f83104e1614081881f0ffa0d24637421380b608442578db101e901ee33d91e924bd016e13f80f5012e0844141807b04260084008805b09620f4202dc21502ae046c24a806b00d201941e4805b0b9615c4455818d189e313473e8e831d0a10841d28551054624a44ad8dcb09da16344b2ccd90a3122ae03480651ebd016e03480651ebe00ec04880c300ca06347398e7d19e60a5421083a5115606840d38e571cee016c3a883df0aa23a0a02dc06500b600747138cf11ce122ae02d818d0076024404080c300ca007498c896505de389c73b8e7119e23d1a10acc3702ae046c061806900ca106470e8e0d1c22021c21088ab042a3852109c40d00f70a0c108809702ae03d413f806500f6084c2088dd7082201941f3818d1c4522d62f785e9092509460c68e148427019473c83e7193501ee13f8211050625ac45a809702ae046c07a80c300d2019402d8251130e10841d2807b1d4639e47618edd052a066c05f8f4e80f7030c034806500b6010c1098e6f1ce639dc14a81a700f60bbc98c86cf19e61a4c71381d31ce24f2c73642138086030c034806500b6066c1098ec11d3a01ec17782a10d9e4c643498e27016e074c7588e1527963a2a109c0c300d2019470b8ea1052e084a70bc0c30429261e032898684a3025c1c08250842b066c10a42138336084a2acc2030a8d094613f8097186e0844141815701ea01942ac841f09ea09447a34dd7831a38622acc41b0ab1326e0328e828ab301942ac8670986f02bc056938f001925ae4b5808700ca10444c3cee907ce3bfa4b5c08100ca38641f38e2292cb1b3c9af492189ea05f245ac27f050603d404b821102ae01942ac88b50cde3b2c128841b1e8d22d645a80650d22156663c83e718cd0a0e141827f07de084404b815700d2434c141827f07de0fa4108809702ae15648778037115725ac436c4170d2115661418211012e09fc0ab822f07de436a141c27f07de0fa407a8283082e106c436428384fe0fbc1f480f5006e025c057801f0ab208bc4558419082224842e58de3237a47143388421074a155c1518dcb0506166c12d9176924310648c148ab87de0fa4436822f07de00dc4b5818d0d223dea436c18d1f15156613f83ef07d203d40348559108b06347b6481b831a3d922acc06908324562197c18d030a3d12108cfe904fe0cbc10880f5023e025c06f806700ca1fd441a815d071e1fd41f683e91dee00dc3388069082e0e2418a9157234e0bbc463432f84fe0cbc7f4806501ea037c0338211023e20840ae83ed1fc2105c1f78037012e01a4010801122d2206c4ad855907a20e3c6d3432f84fe08441f680f507de190c3eb87951f3610647c7818d04ef13bc28c421181ea084406f824b80d6019c2458f9909f21fd44908497093a2592108c06501ea084473f827f1e0a0f9c7758419031a))) (q (ReplayFast.packedGroup 6 0x41944bc90510b521edc3e1924b0eda1eb48258a4181d613c483a8cab0b52291c51b90470776290482c8456a0a325e432a80eb09e2183427a83fb20a216ac3db87c324961db43d68e2399562d1c5a490471c462d0a4bcc4f10c1a0fec8348978a0eb29941dd8457092e2a1a4bcc65501d613c430684f50cbe023c82885ab0cca1bc41a2904106c23c040b3817712f2063c9239420a0e307dc17347738ee61b7c098506584f6168c32a80eb09e2183483285a90f6e492c3e8876d0a670b9c17185e50bb21154299863ea0cb09ec2d180eb09e240f46f4849d1761168e27a85a3145e2bb42d6906515f613c46538ac2a0cb411457c4ca78c1a12742c28ec08b4735e483285a309e2183427a865f011e0fec6538e1b1b8609142d883451e0237d444c906182ee491c2e6505fa08a41c2653c4f10b5218343db87d10f3e419c54d91e109324182444c8890932417a444d03923c22a922d1c3fb09e2183427a808f15e222245158aa30b5618841a28d930bde17c426e81770f2e1f0c92387f10f5a17342d885a3194e19f2838cafd0b662bd2832c4f109ea0fec832906d8c1a41a670d82451949419e2c28cfea0cb35e4278860d0cbe2bc451585ab194a0d141b08f011b26092c57785e919b2186418a85e7094226e2831d3011465418683085851579418667f8abca0bf2bac2d98ae4a0bb1894342505b8c46182c2bc93ae89a70d1426950318c3640c282cc49512a5415e0fe9055859a0b82829c6531e133c2433250518cbe2a34827c3451e01413681e8c18a09707f41734559805a00642ac50498c26364a823c5210b66167a822c6111b25262e4c58664a0872a548218b529923194c1668c90a08707f48015041868a0b5c1b0833c9c97392c12d4559876a0ea42ac503d89323fc2819c7a30f4a1c9c3b8903305c940ee24c8de8a07315e46be50338bca1152711c953092a388a7e6d2730c793ece7d98fcd030e3ca2797c1fb12b9134e32f83671e5e1a2426987bf8bf21efa818c5790c7d40b61bb90298c621a22813ce1f08a93fc60758de89f7b183c2f3497f92fe115a6f4cd471f7909ee13d8de918c536a66d486889b9337240db81bb1fe248ca6e4c33b067e17e46e44c63868e197c16482870516105463192c30be200ac1a0833b036e05f26f4c4f51bd2184c3724de984f637a2812c6550a3e16a4811d2230a713d661668f58a04316a47604de989ea0d1c32f808f245e0b242f785f1050e0a2c26e833b013205dc1b18de90165370e32a851f0b52370a379c6f31bad407e726888aa01b4034961501d8a46406e31986068dcb197c3724f739ee6497a80cd2730c8540564958512a027403c5d884a91409403e25184a713c940361da8542a0170d2478050098c12182c577491380b6244a803c16d0d45401606f82e2a0070b341724ffb81ce0b8a010c02125853fd6220802e8d4f039c35345b98b5216e27f9c1670b313d1631985769d871954290861b0f8a3e92702c629091135c632c860f1ae11e063b887a28ba34f1493987f684f73d1413d8ec28b9f38142e785d10b4a1e042664e058fbe217c3bd8e049fdf07b40ef85449d873b0c725c2a71c953b0e130802d25851fce76187f29fd7126424e8bb49fd332ac931867c9fc70c347f0c1b501ae05f27ded25f1f5b1f3c938876b1c453ea62f284509f4f363422844d98ca613627d2c7cf0c7d3e6e6178c0d0ca63e22448cf6d085e12644484cf399e61ec27c9c7970f6e1f3c9258fad0c7d3e162918f849177125c45d8f6c9f1712cc07b4f89a3ee3db27c3c37506193e16313856c9f03492c1734f7f8e3a0b827bbc11909253dce7dc87ce9edb10bc2634f6b805e0b7c7b4c4430c0d3d9630084929ebf110c08a8c889e9f045422180dc9e8f13ec7684f4584f63c0a79cc01904113cbe34485e90ce13c0e1a38253011e0b24961802100563c0c207865f245e17c462a8dda9e070cdc0be81ad07313c0630886709df748f43214ef78d46498458446f98df20a3a13dc4f504f61c123f6c7ed24bd3b8629085b30b4d3b767d391e09da730bc60f8b5309323b3e16680eb1fc64782762c3cd0402151a761c7d10fed390692582e29c4f18243068ad29c2f06b405944d98f2e1f3c3fb427b882213d432e84d9038a385c309867104f6103471385469c2f390470b457f8afe304a42fc65510bd389e2fa8e269d83194c3cb87cf18bd39f602d88769cf7125c24c8bbe9cef125c24c8bc89ce303ac1734e6f81d639b622b8d8d05cd398602d88f89caf2b345688e4d8c16386a725c2b30b99385e1648e169c93079415782609c2f0d2470b4e41802e005413080b102f538ce31286889c4f148c6954e17851e077c10444d989b213d432e808f068e19c471385e91c2d389e1298177016530ee1a887cb187619f270dc6550b52386a711c4511c3f179417146d18cb21b4270dc51f10bd24f630680eb1279386632986190bcd385e033806b092538369bf86429557186430e8aaa9ba7196432a8ab49b9306d42494dc7892e12645624d798ca6195457d4d6f8932126c4df4c418c42310204bc579012d34867808dd292231604488435f853a0d7a053c089014d340e0d681ce807b00f46814d159f363ef2686c4e91a41342e0d28dc899ff16a46b74cfb8c2a35e2155c2ab19d531162738c4491e70a7447947eb80c61faa672c5a919c9) (q (ReplayFast.packedGroup 6 0x2ba21dac4b1142109ee279843902c7016402a846a8043058c010827b111100862cf802115a2183c0b18bd50cae2f9c34584eb04f629c40fe85ad20c20ed2345c59f00422f9c13d8a710b5a2b445f881630d162fcc6c5902d17d91a2e53885ad17aa195c34584e717bd1a2e30c860f0f6e1f4431f8585173d173e307898a876b262c59340218042197c1a28c8c8043058c7c4868b068a19542cf8163004248dc04783fb201a183c1da8bd717ea2fa45f085a90a3e139c42f87e11b8609143c185b1098e17342168dc9248d0ed60b18c630042023c1da92c3005a00ac2e7840f206617c46c945cf868a02c41b182b302fa0cfa1dac16318c61a2c1a286550b3e008491b808f07f6103c9618d93005a0ed42f885e920660d8c19d833d048a092c0b385771fe62f4c2d585cf09ce2f8c5ed8cf317b940ce1a280b32043096c1b2833a9e0716ac3cb4c639e06318a806c68b0b3e058c5648e2715a62b545668acb09ce2ae4251858520413fce5368a7519e629ba5e9cbd117b233cc5e94f9b89d613bc5e74f89881a4032679c6190b5215e467990469edb48fc62f4da985ae0d0a673c5a919ce357a2cfc68b0b3d33fe2d687968d17058c13d868a952b0eec2418d5e8f470eec67f848389061e8a345c34506ce1a2c6d485c7152a4b0a711d2231abd1e363c687569c37039c22848bb8e4e22ea227c4970776113a6a8c21f0ae5329e02c83d0948f16cc30f867a948307e48f848bb8bb20b82448c0e71bd1167e0b1827b0b3e22262ac92c28b3f09ec2cf816309e218341fd8a4101d6222483088910ca6291c45d85ad03fa1edc3ef924b0ef60b941668b3d1eda2cca45dc3fb14fa2a1445d8a62948f291c60a4a95805a096a523cc0107f622ec5de4891981e309c54a90430cae41a2444ca4101d613c41fd8a470c1a22244488a93183a16b47cd488991123092523ca4101d613c43068c0f184e2a546178657085e16b48408c1e948313c430683fb15ba35e457d8aed145e16b43ef8ae70ef63db2448c6530c1a290453e8891150929060fe85ad1e11222660088911829167e444816304f6167c83f834501d61954278860d0042023c1fd8a47148216ac3db924b194e386c6e181fd048a16c417282cb0b9a0cec1b29246994f0fec5238a410b5613c432a860d0fbe1e9c3db876d249603ac7c490611c45290607584f107f641e41fd84f10c1a386c1228ca50caa16a43ef87a70f6e1db49258a40948f0d1432f8ca7068a197c2078f01148e2f340fe83bb2065329e54b8c8d881e3c022cfd07f0b3d2a06014825a8b3f03ac32a84f10c1a0fec5408ca70b561edc3ef924b0eda1e9c655904b1aa216c4646859f048a1784652845109322ce26a8c3450042197c04785cd081e0b1c923867125860d942f8802d04b60cea653c0eb0caa13c4306906d0b52386c65387b7048a492c6528cab146d2a06075865509e2183454085ab0f6e1f7c925877b1956412c5a48c051fe64102540c6550c1a2a3c5408a890b523542840c4990fdd41e653c8a831176297a7c4c6550c1a305c5468c030b563e22836ca7911222a0a826c4f12099417e07289c0911313c40b19237111241e430683fb1b8616c42078d9320be17a42f6856c911313c40b1923707f60d1413d908120f219543068e1b1b8641b43db87df048a16c43cf877b20ce222483e8abb1fe648ca444c60d0caa1edc3e88888a0f3058c278827b2102195430683fb0fbe1dec83f9078a103395c83fc613081e364a83ec5f90c0615b283ccad915e23db45714bed94e22b445f38bed164e2fc40fe8623275541d66c88456a06703ac278903319c9418616b8ca506c218ac18b824b0615414e00b8b0ca09f1d1c3e644d383e20ee4736416389a6058a7acc51d0c364ea2769c2cd0c461a6a72bc5a90b5628aa552c61b1549058e27a904902c531262a48545079a31226fac4ef17b9058e27a904502c5168e07189f082c709ec27a85a31da6395c0b1866309de2f7c5ed8be114d607f428f8619209e47c20b1c60f09ea023c1fd8f5902c6414c6fa8bf0a0a71254307865309ea0fec8298be717be16b40fe8d93094e19942f789f720b21c9c82a8b26a0a7183c32985ab0cca1c9c82981fd1c364094122858505c20b3483a505397b6128c5cd41638c1e058c5f38bf10b5a414a0b1c60f09ea023c1fd81631beb2fa44998e1b1b860d1412285b120c237d20b1c60f0ca6058a83acca5161d3d665368a7114e63d642d490538b0e3b0272bc3fb0b4613d4047887b15960d146c984ef1cae17bc2f8824509ba0cec0bb83630165413e5ed858517313d665398a6b09462962769cad517e629d45f58be30c1e07f427790250b0e41145fa4d7f8c6a0c3a2d1c4f52092168a6a7c43f14f532ce31b8d7e992318346a74a0983fa25e67ac91e082c718640b145a384f6168c4bc80eb09e2183427a8a0919663b4c82781fd0b5a41146178c9116a132ce07584f10c1a13d4769904f03fa16b46599053185d413e32f904f15253b4e32f904f184932ce10282e70e4e19946a18cb3063203da504d051141213c481e863901d618347698b3d150a194c65590698b5a1c82832c24b19b13ea6925876d1f520b92504c0eb09e240f46f484950942282421f90598c6e044c246505181d613c46f4849d1779291e32f904f185125e632a827b0b4603ac278860d07f6) (ReplayFast.packedGroup 6 0x47b630185f50619159e2b38606a3d710bc22a51e98b662b3a865c6350ae5322e64590caa3cb39242b785c504c1477e5f785b317e143ce31b90f29ebb44d47ae8f04a3bb0a3414782c504c1476e10181dd233d1b4612386d0a3b3398402d84991201475e12382729b83091c8d78dbd9b7a1682397c8471b821cba5c9c6590caa2e4a7b4c6331ed14756045808d246540d60479034a3a706fc19e51d18cba47422dac847001a16d43b351d1a34a35d621f8d74854f154c26f4259854e09628e7c247064d473602c8542a39316045d94dc1a58a370413387b8a20b077c12f41e18c06078488251c7836a035c08c51b1836e4a2a260c029098140d61d4802e9f3b3e745ac849d16cd3e7624c91b09d8318247604e519ca23f1c71c81231f391d7610b8bdc800b00143ae4e7f85920a3a728ce7f1ca204a481a4e7f823a047c73f51c5856209828e1d1ad146116d610685b4a18b4a940064c8ba18a128c6454e278c1e389a8dfc1f7221d46f6089919f190646e615a8220a36f0ae42e451b5896e122a779c3e71de5322e5878b1309322c6a53dcc8b14f537c631a91a50c0d2f1e2c08bc6845308a47468df1220546c62518b54a35f07dc58451ad956e091c57c51ab8c6e3da28d4ca5d093229628d2c2d923493b0e5328a87092e29ca75fc6091d8508a61148ebea34f47748d9867923b5469616d802ea3430adc11050ffa1fe27842538b98a1ff128424c89e2a1f7186487f50d1a2f646cc19290c080f7186403d4ed7a29a449c1158ed6a187434486190fb17c108a611a82291d3d45fe76c917f045e45428cac63708860b6c30350cfa32a433a39fca4d0a1e06f439f519f8c6e49ea8cec1130611322e64584b6a32f183c36850cba1962ca28cac49d09322ee275fd13d1be23afa000c0630001464608b8c88a31b034c06a8606a30b461489e82331d7d462e16782cd1609462664287f6a30f085c60d50c98c7e1fdc8645185846208ec74f47f38fe63df262ac36318a9127e501849f175d460621784e921e145f6319856ea11707f484551798c6a15ba3c0c781042943c687887de903f0eec2c4881ea1570de4855833a8d5713e435551778a4216827dec2cd1f7a125423380df216942168428538a2e718cc30384538a52114a8b7c3c308d545b62f284c8a24b16b4892516b8af22572520c51f0b522902834c7cd0fae479c3ca92750a2a0d2c0e190688fdb18643f651658b5238663058e1899cb39d467251258c1607f43db879f24960b9c17080df0bc644942354d3b8b5234ea8b1c4950e9d458602c8c309483161c520515f859a18843d9515d887e12ea80dc4410a52406a8abc5ad0b522a4a8aac5c31b1630f42e650d98ef6436289fc5ad0b5229c269dc63d23de34ea89dc7af07f616e289bcd8d08a9301e60382e48f031e04672502d85ae40b466c4ffb859a3fea899c4af0e9d44c60fd8a32a2570c643245125877214f23c7c78f0a29448e28f85a0a23b07ec88c4e238caa388a88dc4ed09ce2e5a88cd0551a6234ea88bc1fd222b39d469d4d838f86147c6c15113a4e21b624a3c2170ab91d6e925909687f3251c3ad83f8952b125c54a50258c164092888c50f0919443602780f89b9b0adc6e64d0d859a3432883c0e720e944162a180590405295e32f8a56a1ff497c8f4867ca1f712945d050f9893e2af287bc5b109f2417287ac5b10696495a879c4410c0d43c63bd84c89b2349a410a4d0d81ce3644686464b8632192a877c24b21db0bf419d50eb8f2e1fc433d50af86ce42ba874c6530caa30ba873c7d50f561572872c2b7043d438e16690b49123128444850e18a46151a86fc31518b1437631790a8a1b748fc92f50d9885e1ef2851cca504960d848514cb38c2632ca6b6c42f1ad9434686890c2a1af126424e84a113c54356310867c8edf07dc3b750d18936127c5db50cf97c6128c5d150cb967e125c58d50c98c362bda6e3cdc7158a2ba424b8ad29b8f43246e384a31571432655e849d15954316590849d1625430e50589eb092e27e285fc05b10210b7616e833a969f186430e861b169d42f632b865515b938363048e0ca1730cf419f808d05b942de045808d067d0b7616e82df005d42be19f833d011a17e485750b58c1e48823dfc7bf215142ce961841ea1630a9c12d50af86ce493c19f90ab85661a1a52bc33b14ae181a854c3670d11429e30c8da2a14b405433d4e1f9c3e1322654c5210b6632a467650a38c6e3362850c49508d9401621685e5200942660fb82e0a0db10dc8365005a00a11aa84bc1f720a93ef630e8fbc8ff318b43fc50958cbe00bc16e87f8a0cb32941b09064a127038c173508f838e1642702c4371c09423630c861d16a5262e4c585d30bbe368a845c7f7211347c43e785e31ead42162ec8e74a10712542345081838e063a83fcd3112b9173e2d685ce98c7197c6315079895e254a702c4af1c0941b625784649ae7492c6b95069863a0e5a2e7c1fd0b9d418631a852b0c0d410e27784eb17f940ce039813080433e24010502d84960cea806d233067a0ac412d4ff389de13ac56b498b8c12262a7c4c61509ee364a2f3c6090bcd39062d58a788d8f18243634dc9892a0d72679c4950c853236942925e98c70b5c67d4beda3de18f25e9c0df1955262e7de87b70bb23902444c52703fe1512345c7cf01c61bac0c7459f89de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aae0c68ca2a54f07ec536412ba6fa49e4953812b18f14a9e95386110c2a4aa64fc80eb137d4a9e3088615254e26cc6b789b6a54f03ac30a89e1140f128c4f84825904a281a0b5c16b109d498e2d69262a53f069c3f44e238b52388a73dcbe91cf6305a94bc49d252d4a765d88e7b17354a6e33586130c2a004c94cc027011235ac1e890b2a52f128c5ed5295809a1a72946c6130c2a1a72945c6110c2a2ca45fa835116d94a262f485ef036606bc246528597ba129c4fa528189321284503527b8be219b48ea80e8a4f349e493d85870b124a02941ca1701ce2bd2940c61101d62b1293fc5c5016549f62e285cca4f749e4309861124f612740758aeea4f7184c30a891ca4f3184c308861524f22fa42c58b9aa4f3184430a85870b122e8241ac043106949de31a8312a4e70f8c249526d859e091c196505d83f646224a3c623128d394682e85cc989f394462785cc8f7f06cc0d687be86730ce40cc8a56a4d70b343118217213215743a3871ca4d313c485a4827904e136a420c5b11081498e0fe8d3ca4c30c1410f525982da1f4a844d0890e9d495e1b688b6a4a307ec69e4825904a48f64809228a45f13dc1e48464a3ef47dc01751d38c5e143434446a986a218742c080af0d521fda8a1c1b923a5448627a84da815f085c05745bba24216ec74c5121a28608bc1159120a287442c11a91428b6b19a414385b4a3bf07741d8508b8c3216b484551cb92520db43708dcea2cf10dc31b8113091d456e30a865d09e619c282ed05d187a495a7bec4fb1ef9429e52881fb14410ea686283a900192d2e21b874f16961192628c43718a1419e833849d17d9422602b8464a10b0d4416a83269fbf183430789b29e7742147ef8f3a9b9702346e55085831a3cea79ac18d030a3cd283bc2b304c141ce2d891df0d0e2fd2834c36f0d1140ee30684f10f2d3d467a8915b0a9a459a7a8c5510a9e472a79fcf3f031206147a84f3f9e7e063483b4f4d9e9a3c4a6adcd5b11a5400600c92029f633c8c7d881871f8d3e8e7d581871f813d367d181871f6d3cee7a681851e753f7e0c490729f2f07dc0fc8aee9ea73d4c55181f7147d3d4e0fd81f9143d21fe4be886903fa227242ac87f10aa07f449347318e6202ca5a5c0cf00ae2d2a77acef509863bc27a1c4b902f928566848a149e6f0e0c3384f31806601d2723c3fb09b5304e16a832882f706e40bd482b9056391c71742af810a020c79b41e583ca0abc10f4be598262f9424c8c228f1b08e471645bd8a9a0f7c3c685bc9ca30adc1124d8389e625aa69ecd3d0baa421269ed0890c7d32be0758c8d89e237a25b9c4a71ee516462778590934f13e426d45298a520f842b9467b8c3616cc33d49979a7a49923b9c77308ad261630285f9091924ce49989a70932268a49cca73150e126c4d54933894e1284535492d96f60d4459c4929839a0e6e1b5839a8643110c24741db8642076c5b98cae91db147c3d087ad247a14e2463c349257922663058d828d4b188435287c0911f06a43f446cb884e3762076c6cf0d9603b243dc08d055e02ca427c421074a0f5a41dc3850ce1042e0d4810a906b0e841f2844b077920ae09481231f2d2056279888e901713b481d48059e621fc2400c2cf214d185e926818e8bef03ac6554557859a0cf21bfc2cf06510cf62539210815f0b5417a407b8b6201ea00fc01f0c52244a00fc63300b624242fb8637015e39f402d8617114e0b3400f8e3509ee037c23284951b45007e2f483b900b6007c1e484f7120a025c2d6922f109d02be31486171202019c032801d00220dfc67084f9015e226443d8499067a200407c8e510386155a19ec87b0c2e019c032801d0022202a057c37f19c213e431986171202019c032801d002202bc19e8805125220ac405c5570386231a402cce109f218bc31b86290c2e20d44028815107613b424c87ed24be0d44405834520d120d641a806700ca007400888c781f6057241acce10c5e070c27c86170aae24e42c087f30b6624b22abc4ed0932323219ec901015e02b41bf806700ca0074008811b094e03e419e40af8c5e02b41bf8ce10a1e18a4480806700ca24cc7a980af106a126c19ec1cf1ca102be31486370c5e18cc4c28ce10bd217e400f806700ca05740b08389071e03ac057833d09a219c21bfc6291e86244a057c8c7132e02bc056806b00d223b41bf93c506a21c747ef900123ce155c6764f439cfa18dc02d88a70c2e125492f87cf24e2016c7a18caaa49f13c422b5245823e047474152438cb20b3c34d5241a4e21964167869b0f2e13948024e2580ce01947cf82331c4925762d4879d0f5e257491ed12303e20914143490180b6240291dc2c90b9948e62b491a086bf068c1af48cf823a233a891c5a922453e6e2788f9a9abf16a46af40a7837e029a01ec0b900792e4e3298b92993f13cc64f50098c1e402291ac04b24d933fe3058cfe9257144c495926492ff18344bf5229a2aa22da911c0eb278948863fe921ba49a4f12855c687056642ac19f80d902f9484e167921181c6368a905c4eb085e039422892590ff90dc6156839086df0dc41b780b29fd73fac5cf84a317bd482627d87c09de70224047841e9dd734547758ef31e09480608a83e3091d47ee08a830ea3ef46948d551f58c0a320a8f9c2b70b9947be29283c70a85391e094811d1c8d) (q (ReplayFast.packedGroup 6 0x3aac341808d1d36022c72d8ea1064a0684063834382e2009c00983430af60fac1f3897d1d523a8c25783d0868724544548d1d096612bc481881310f2343447d4171811e3a9c1d284210116396c0b886e709221002183c08b1cb606840478ea7074a1084261850503eb3a3c3c340958c5e17e40558025044e02a4046808b05060d0c04a88c513022654475855106a23a8204ac0e901560094113808d0b9202540fa82ef0aa222f44c6835111c50bbe74d859b1d5d07d675a859b1dc902560558025044e023c76f8e4f1d4e3d4417788bc801302ac054808d011637cc00480950bf218d41414095860e07d404a80ff1eca002405580250ae649842b980091be63bc4324897d0b122452183c08f011644746f9865d0152023c04584f50aa5025604a81f505ff023c045915c83eb37cc054850e812b00246f9808f011a022c04a8e5d1d76391475e84c3060d025604a8df300120c1c054808f004607d477e82ff02321d044cd84fb12d10bfe04782ff1da907d66f9800904fe07d4183c0ab0152023c011808d01160c1c14181190e8218142718950860f023c045863505fe0c1c865860109c619244a841f5874a10842a580ab01520234012808b0c660f7c3ab92c103ea0a0c3018d5083eb0ba418389871cb6130c755409584fe025472940b988c20f4204ac08f1c9e0e940458e3f084e130c2a58eb0801337cc13f8063011e022403f808d011639643138f3311063bd47318edb075a02e471f8e091c8a394c72784c3084e0e94200829d064a1d943b184910e164bf41798d0b012a002447940b99e66220c73181a70a96018c047808900fe008c046808b01723bf47108e691d7a1084192829d03ea1d44999933f266e32e405b8e9703123a0490e8e3a83eb023c77e83a508420f7a05cc54b011e009c009808d0116109c05c8e671d760c9414e81f507be0e847748e0507a107d6045808f1cce031c0468ebb011238743a88755267e489465c83551d261c4c08d87e48173152c044808b0fd61d4497681f50172382c19280c71a1507d63f587550f16489421381a7011a022c72e80c709862e2c0fa83510a0902e62a587eb2666109c0d3806300fe022c14e8eb3266e02e472f88090b9615c2731c54b011e022c76f8e631db63acc7714ef58152008c08c81450c8d3b6e0478027218a02a40458ef49d670e9421084c31d633dbc3f54e8fa68e1002744ce91116539666f9899b113a25f4009808d004a022c7588da911e208240fd8e8f1cb20c947444eb192fa004c01288cb1d2223c4104835103f63a3a748c08d0116384a6f9cdf3116d3996046808b068e0cfa709c345067d37ce7098df31322023c0468eb31daa170c2cd8eda83eb02340458e5d1d7a1fac0fa8d0a9c27170c0558025260a15c245fce131d1209bc758427f9d2209fc45f85c31cc93bc605580a9011a022c17e82829ccb023475c808f1de23be42cd899084ff189c3248f330c4e02ac04680250116087c2b9860304fe11ca45fc8bf0152023c0458e651deb154c27a850e9ccb022c732808f1dea254488ec43f09c53a9677c854f1d493a460558013004a0884752822d04123a42839c08d1d72023c7788ef90b3626447c2898088c713dc1e4846318ed419e2d4911c888b13bc2788b6682f700ac22284bb02f6136a5f6cbed1abd3d162c290669b13198c6bdc58724a134be27584f116c90b4e2778bfe81c30b4c07082e2938f13bc3cb427984f24c3237cc9ad01d6271a0aec1dd247104f62f8866d004a0234009808923aa3624103412ba4f236fc0ae839302ba04ac0a986f9027a046c93c8c7919de36ac01a80bd00ea1ab497c929f0712374237cc13d02ba04ac93c84950bda17a430886150bde016c6e39289091e1be40a98c7907e6378c94d920524fe17346a5856e820f030c08346f9892a037c336816118fa051c9018d41002601346d9844b0df24922634c61d0392415209ec15d025604f493c8dbe96572b8c0fc8a2892e3016463483d082bb18440ae86151b8d1a960fd81f715050576075815c8bc7178c170415d892a04ac06f92ab02ba019c93c86130bd2184430a85ef1a5e1a946bd811324f62ca45918111091207ec27c8f4506963b44595897106ce2c7c92c8b009e8b18543098b2303f6184459485e90cda0e646ea868716561fdc3e7879d1f8a2c9a6bdc61502262a72352c49524f204ac06f92ab02ba34bc03380ff0bda17a42f8866d0c2218542f782e924f61a9456981110912187427c863f0f9a479c3948d7b20e62b5493a83510fe62abc2d8833b03ca3d148f48ad0a0e719b41cc85e91baa1a1a6bdc6150c222b4c30e834b1da20bdc56a82d506ce2aba352c4950256037c955815d1a5e4a9c2f785e9092a122427c86110c2a184c5f481fb02220b34174927b00ce03fc6bd834b0d4a2fd44b8836717ae49645b64d7b8bde17a424a848909f2184430a82e90bda17c433683991baa1a1c5fa86a525160cec0f28f4520e62fbc10b8d7aa54f0b3424a812b01be4aac0ae927901fe187431f87cf0f9a49c439482f706964154463924983ee184c30a92a69bfb498c5354d2f892a04ac06f92ab02ba019c07f92790cda184430a92af0222044c93d8dfd17c22b2c590861d059a34bc17b834b249137f669985111bf94abe24a812b01be4aac243815ca55749e4699927918fa4aaa3bad2e50ee9) (ReplayFast.packedGroup 6 0x94612882330476206a128c25104620634708459b9a423cac741459581d6417a2a9c1e104090a9e28782a701650d0e6ff83431c7a08bc7f34505831a3dea1a1c343046238b2177c6290c92191c452815101ed03162dd82ef0a0a031217fc44b07ca2782177c5bb046e08e41168e9c84ff2af49e28b58834b18ac895408f82b24df200dc017005a0f42004c08f194209fc1778207062a0024009808d004a080c7ad801b1302224c47181f703490bbe009802505de154a004c581001109fe0048587111a0bfc32b84b9011e0024009808d004a08244bb8ca110ba361413f88df040e091c18a910e84ff25dc650885d0b5618242a9827f05961dba17fc2ff0012162c47f453381d649a2047c08f107a002431c80890046004c045880301e6221c253832f0a6622340d084b68a67161c004432f865e3ec2136c4f109de248a047c26d011613940478d6104ff13bc275894084db002413f826d034220a42c2881284db038c004827f0026008c079883d0a6633d4044859512c6071c4c58f0f04da166c2d786bd0fb647f4714459b80260094297853104123ed22cac0e30b7a0022299c4f722c509fe009802301f2166c41e88190012182467a859d0bd609fc31686550b2a1e5c3f090b50f6e1f3c3b882cf059a492c29988d3115e0b9c18388548b3717ac004883d0026008c07c88190c12166c316c931094220ca2cdc59d19ea02ac044808b0caa166c2ca87e11f6642d43db87710bca0b3c166924b05ce07c47ad85490b920ee422a88d3012a22ba2f5c009107a20642f58de9126117ae009802301f220642dec59d19ea16544c5459d811e022404586d31f5d134e58184d31eb5138e071898a84ff20a42508926834313dc1e48ef2803700242c3858110ba3d6c43040098152002400d8969034209fc4a884e3039e20e443a8937093616f40e3859c8b7b21d4011801301f116760728fc689c7023c045847108ea138a1c1c4f91a5909fe00d81a1107225a40e380a9039e002413f88390046004c045889d01e6038c7d0427f907225a40e380a9039e0e0c01180130986227407980e31f9211d47cc827f1f8d0e0e04780890046004c045907b01e61b4a0d0c1a110ea185400480a9004e13dc2ce850f0cb60f8c45b85c30ce20e0c2e6459d834213dc30a8009004e48b421b84b118a212346c980e8834306842ce8009004e362c1f1459d8b3a002401383e28b3b06842ce85c30c26196c45b8b030b9a105c79b459d803626444b480090b3a25f449b808f004e004c0468475122a0f4424b83bb238245d42cd91ba8b3b170c0d0c01b034213d4153c65d0152023c04582a6834326444b4899b015225442878937085e13ec329860d011e022c2de85eb034223c40b690bb0b2a46020d0c653126e183404780230026023404581a1067e48cc44e80fb11960d2c16580eb0c42265c2ce90108bd702240118013011a022c84f8f75031203ec7f645bd885e13b43378ef30772245424b8df680370024013801b07c50d0e119823b1fb5006e01380ab0036008c009802501163ccc3a088830506480c10f87e708e642e4257838701f20d0c40c82030a0a15c671582371c5d154e1a291d4875b182c6e1428386920d14103400980120eb479988b3003602a40558f330e62004c046802501163a441b382830bf219241c3834304061416119823b047244021d6c009047208cc1d688f1113a022c8208e9106ce232c1a5899b059a18842f543ad9322002411c823b194221a42d591d70e22492c584889c86834ccc42741a185ae4752004c1a11e660022183c08d01160b5c1a0422783123d22004c0091312264401280ab04420684009808d0116410465088f110d2091c28291fd062a21a4009808d004a080c8df889c801300247ad8013004a328410141a18012068411388b3004a3a445868306844f068400482270759141675c85511d350eb6009808d004a022c74488b3070648cc177c2030c061512113c1a105de023404588b31cca0d9c1a08387044e17e4324898883430bbc0d043779e8237ba0d0c37711660d9c0d04343811202341a141a1875a0ddc00480ab01520224046808b050646dc11385f920e626240d08649071208c470a8e5f030e39ca1d6c377001202ac012821f060f02ac054808d011637ac183862d0505099645f83ad1c1e099470a43ad84ce09a474542278156172401282271d4a15440d04377811202347488d87040d0d0e1a3828a860f17e461b400980120bbe009920284ff126c49b41a5848e443a0b8c18905c90256046808b06ee36a2004c095001205c4799898882e302542be8f3312f903167968e86812b002413f8095018a06842a88989034605c432341a3815617220d0c0ab0b9202ac0128227011e3a9c04681a2818b02ac0128227011e023406281a11d4e068e1778eaf0a9a26020d0c551131234740b8c551011e009c009808d095e24341e883e71d6e3ba4777829b08420e942cd85bc818b03142a881a112e903160558025044e03144c481711a3906862c4890c82e3009c00984af121a0f441f38ea2818b02ac01282270116396c05480230342390c08c8171018a38b409b8e9e82e302ac01282270342390c074831f0116396c0478ea703461a0c75584c3034a05c20d1c0ab004a089c0d08e4301d20c7c0458e5b1d42068c1a141a1815600941138673060e))) (q (ReplayFast.packedGroup 6 0x32d40f98ab502da2b72488c3c91605049651785ad15da2c0c5798ac30c72184c3318895112e15242a181e12526130430085fb0bea48d4092805510422b4424e8d7d0fae1e5466f84f507c63bac57384b70a2613e46ae8d2b154e31340a2891099bf150c2fa8895112e2b74573851309f213ec8348afa8deb0d2437a4cd581d6493a665c0eb09e2063a04bc097077240c43e792410f9901de16b80d900ed140e319848e8233140c08c4cbd80ca0aa490188b9107a004c31982ab072247d4246455d8a4216cc2ae4c858c1618345cd4c8189ee119205cc057017131fe260895a98e30b3c1724c4b88c203da61bc45f01ed079e186830f056a079a5fcd0cd207e048c74f4bed895e49ba28bc6250a2d2dce30687ee940f13ec92d437186e21a224fac36105ae31624cdc61d132f18249d7499586ce0dc4854498d86a229524c5c1132526012c8d291da930f13d46ae45e38c1e1f0c33287a10e4e178a4c0c5ad03fa1e7493885e38bc614e24bbc741139d25d64ba8a1909622fc24bacf9917e125a630c8b7292c732143a249558b6645da4a0c2f10add24e610293d9041124de7ec90c7031a3d8227ec4a309fa3db2370c36f23a61b82499c5790c364d221b8c397072a0dc43434931a4ea1fc4399877d22da0ca2493c029005a31241e847758eea039407589ba8eeb27d40718ace895713c473743d7884e14441eb8775095502863a886af07ae028403a490d826e25548e981188a03108c288850091f7108c66f48f38f6e176c29b40d581aa3fd2478c34922b5209e4138d608ffb312c3fe48eb892a1462471c58717811e3e27d878e90bb07ec42e82e691bf126436348d3829e4d8226ac33709a9232e32c85e6918b13dc78048998b52226206bd041194a0d8406b8d1b062522fe08782d71f0d22f61e588209127176c8f847f98cb610dc3a7916708ca03c407783e1234a1fe243cc8791282186c91e8bf890f318645ff485d9a6214ea025c0550096058242ad18f22e20c94856484581c642d240dc24b24ed084e0158212903303940718ac88f774a049424721868a0e5a368c60f0da11bd61648394800701a400145bf88721864485846b092a0ee45f64171859e16a40fe926d048e05c46944567859a48422b0c437245d1216258874e884b13c40758df908ad0f7684b8aca87b31c8484b435f848e4212181c4f109de2f82179c6570c1a4602178c6030bea0c2a11cc2b919d50406068817c800707741d540019e4e0004001810080033c5c79380090006381c00082331a963c4a0f3c1e70441084626b92c283d3008c00e80b2825b09846ed825a8217158c2b58606820308ec70340ad8ac2159a002c0bb025a01d2001c8791e263c9c0048001028e352c42a400180023c4c00188791c0d000e793800104663c4a000c0b100063c2c0028001015a087c00b881923f902b6001885c800b000c78580b10236001470391fd002e211410f400580063c2c0588f19015a0c0467840038162040417488bd1c0e0004001812300e63ca478780ad035a06cc0ee8d0719963c9491c854b1e3e042c2138004820302c410f801703ba040408d91fd015a381a080c0b1043e005c90180019e4e381c058823904763c4478c8f1719e20c0417e8f0b0002206a056c8931e21001636b875907b9000e79380051e1e06bc67180031e3100160968f191e46000e2d880b104663c4c0018f0b0602087c11281e908fa0842001c1231e1e017c03781b11e360a940d98f250cf210ac0d68f0d0106065c05883ff05e64fcc3dd85bf0a96089468d82e906be3c52000ce0701763c6c0cb80b1000a3ca405682391e2233c468c842505d2152c78f83ef00023c940dc8f0d19961bd408086d7244a3c743ac86b300ea000c1ec842119a902b60568e06800b381c00280ad84763c5a002ce0701760bc478681b91e4a10ac45f8f1b032e02c405680a900ba320463f82391e223c640ee8cf100023464174830305f23c7c2b1860701b60eac78e93f5020200143564425816215a468340018176065c1f7842700020a9414b8f290b963c5a178c8bf1c0e109478f842905e208e40ee8f10884b070c07f81670382320463f8485018e22fc70382f1084a3c8446283af032e02c405680091c0e320463f8cf105d2040478e8059240a40d48d2856323550bc60638083032e02c417848bf9c0e0a7c15282991e2a3c6c78b88bf118b08e478848bf9a1e0dd467448bd9e320c549be48b9a00247fa457c15526f9086610c92bf1715224e11c8f26911b34241304879828e3c441168f2687570eac65e485d9e320c0478548559e2208dc78b484586023c6241ed053240520ce14f8dc49053135c91b46838d0646da40dc3931e1d20660a08f18901331c41bf46bd8caa1af23f5d0c321fe435c2548a068f1710dc93947878942129c5ed45939e76164a23dc47b08e2181a242c481090a079a3b7d1e116911d9654b8a89093229d23b1c93312711d5e2ca89fa8e634694641471382220582385c1170dcf18dc24646d38da6038c0728a248da7268c075899c8d7b195c32c8b748d63307424d8bf08ce704ac6dd462d816a1ac207dc05701f517ae0db80dc8b7b31cc0958c428b770fd46df45af8b5e44a48a8822b1db116be2d78233045a3a322d7d10304723a7a2ced18522fd14160dc84d1254509461a1859b04a222e4422822f0a09) (q (ReplayFast.packedGroup 6 0x183c27880eb1e113a5e90b917c8a7714740fd853a986718546194e93868a0cea747c0210e111c1624e849914b905d60ba85090e093a360fe89569d1707e48984e87887e12320ddc1bb035e0e5a741c1fd12653a065619365109d39fe8ab8a8d0b563092737c1fb1cd33d542be907e8a7715f429d4e67a45e180463b4e658c3e13ec9324e6382da3574911851121b21c7272fcd8d0ae939760e3849b2415396e72e8e5b21f22b2a72ec9b1136e125c4d94e5b894a126c55c40db83023f8406d802b24e5388e3058e229cb312bc2b047bd8ac2371a194c7330efa0ca42f287bc8ffb06e495147ef885e05b432c82f30fde14443fe4e53838e038c9e291131c9f12948194e4581be121271dc437096238ea71fc61d1fc938ee2329205145d38be3048f929c5b10dc24284b1145e2bcc1d384649c4312642ba4e1f8362474a70ac18101b600ac70a40d981b24a8c0db8c589c3b16042c58ac09c2b18dc06c92a31fc206e48c881b71aea0f8a708c61b0b0218fa707c4950e9e1faa705c0e3139d24c629089468eaf13ec49845958b2a1d5c0718ad49c1321e47f24de187c637826aec16d01d63572703c21d2339201693280eb100924c60b684eb1261381605591a51c092c0655b80eb16d92a6654c80eb1601381631b92f10e61206640c89ef01d626d2557caaf1aa335444d74aaf81c603945574dff89d6063c37686e924961dec70f4df99bf215d204dc0b7013537de95480e501c62b4a6f9c8bd088937be2778b809bd713bc5f14de99f9638a411d8fba9ba73f2c92290369b8b180c0f349bd859e07ec4de4bf3983e12d45f94d9797b616a45ef4d8599c62bc26bac66d0cd2042c1894d6d97121d145c34d5da436332a6a8c0eb01c62742694c43f0a0e25ac31781c509193486150829d2271346600f8d969a1707c42554d079b1a0b9267bcd2b19eb11e40e2870499c741345f54af981d62be261dc5f90be217fc302888c95f7180c2fc85ff0c0a34248f24af986a23fa206cc0d903012bce07780f1005d2bb62798ce28abb187c2ae40d785b6035a486c0cf1219066e0cd93f6889f13b4227417b881205ea573c5ab23ad2b762c3905c8b6b197c2da48958ca622523ccc799116d1b0e27886c295a308bc67b4ac388423d8a55ac4f722dd1cbe975872e954f02d47984a9585921d0a517c4b122cd14a6319852882430484447487b80d221ea494c31512511c262798708855f0204157437986f242aa4dec5a9222924f62768a94921f13c449e48f78b56445a44bc5a922312256307915e905b16b46944799921e455236fc65d1ae91b261a48e7e8c970d14857455f89d235b2289c2d920c112d6278903c88ff18243078ade856b06ac33c88f6844b0ad4112430b894e3bec92d42c3896a192a151c4950fcd02be31180ae83e72b9c68381f315f22b0c67a87410fce26f425781c700e62b4407281310dbe1e6428c41f395860a8c56e85131a4213d42898afb03e62a9c31081250b620b0c57686131b261c1455a8167187507ce7998af903e62b7456182a395ce144c57d84fb054507ce28982c315da3484092861303e6225444b84f51b4e364c1a4830a8547128c09285b10a262bec2c582a2861710fc31b86130e0a136c0e28559191234ac2af8b031eb601646f841258a262bec1618aed0d9220b4579861f15ce35e46838895112e48ec2e68f33058e2be42c08a2f1a1613041858543024a180438c88df0d8e01548418ad086170b0c576923b0b9a1b247998af9105a0b1c5178d0b03c22bcc2c085131a422bec30981f3112a225c20b83c9248e1a447f5836b234e0c2423f830a9a170b0c576861303e61524948886d0b5d28be1108d190a4e1512416cb031eb6148c31a805924764dbc2b746c985862bb43648f5b0a461734687917c8d932a9c57982170d922be42e68c4f1586160c573915106360e4c4de81c721a51b26553851315f61aa455a8ae71b0a0b0c57686131b262b9c2898afb0d9213ec27a8adc8d93144c57d8ae71a0e3542289c895112e48a4579882d1ca2326c57c8aa70c36160431f87cd0e5205bc1a58367015e2ad2161c2c319ea2b0a161cae71a0e0b0c3648d5d09f2342c5178cff0f22144a6aec2c30c5e225444b90688d9318bc85e86c91ba5342e91d82c3105b225444b86e085872b9c1618af91a0e35e457d8d210c3220b43e787d70e6633fc3ca8a2f1aba13ec56e843f09ea137426d816700422ad43e58aa70a322b9c0e181c71aaa0c544de42c38e820b0c6838ae7137a071c56180731f12342c56842c39a0e0b0c4a98883063626f457381c7095e2b0c56880731a150b0e1618f33154d0b0e5798ab503e62b9c3a08ac3137a071c0398217058628bc1a48f0109ee13d4568920b15b9357657d8d0715ce18646ae492b89f624aa49cc2c9127239fa67acae70946129467a8af89b87189c7c28deb1eb636a615b8cf09b0f13bc3db4d2189f234826bec16709c134865738d21137a1d0457c8d071afa36162518ac29afb34844de8ae715f61d046a88af89abb48ec2d890a49a43341c57d8ae71a422be42538d51a47e1d12690cae70c52191c5618495095e01cc56881c715ce13b428a87930db603940984d0b877603943b94d0789de2b9a67ac741137933ae10d81ee99d313ac0b690f089b3182426c4ce3993e10343844cdf8a3a251a0f9c65f0cba) (ReplayFast.packedGroup 6 0x16045dd4e19848e448a70bc3b901be4282702c79b0f4e448a6fccbbf201e2ec26c1c1671b0537ce2778b129be313bc5ac4dd581ba22f40174dcd89d62d5a47ec50711f9372e83b828a9b5f07dc0fc8abe94af2bfc5248a09155906660dc850703310e0e1c182df86ce3a4412c4199833205f416f8a568023004470b42a780220a9a370c0110dc11bfe00886fe9b4300447524d8d80223a826b6c0111c592bce0088af29a970044702498b8022262a1b8c01106e11fe600887f8924f004449340d580220352229c01108a534a6008917284b3004412c43ab80220eaa693c0111ba908e600882388e6300443984d19802237c238cc0110e3133de0088f6a99c300448e54cd78022394265ec0111b950b7600882dc86df00441b74c99802240d2644c01123a131560088c54990b00448d24c71802242e2624c011212930f60088c489873004464c46e380221b8a60ac01119ad0aae00882aa897b004425e439180220e425cbc0111871245e0088c3c922b004492340b3802202ca017c011005d10f6008843c92271ea44a349038b5a240a482c0eb01ca26c2481c1fd1d350e0e1c184f50a0e362c47ec62f19ee34a243bd2231579204664885d70bcd1ece2838d2c870700441c18f33116648a43d98b9b161e2e742be8811173d1ece43b83831e6632143d9890290ef21dc5aa47b3802222cc91487b315762c445d4857d20ce2eaa3d9c8fd085e019c3d98ac1176603ac7318df892072e9c55f891d1bf2398c5d848fd962639743a089c490ef00441c18c8500ce23345ad8b57245210bc5ae8aad10ee3ccc57f487783f614741668ed31efd1ece28e82d50c46085c2be8da121ee0ff21c1c7b307062e5c5aa8b9b1742296455c816d03fa0b3c49987d311b22e721c1c011070621dc24c891504b121de008890304b11fb67ce8b6087071ecc64280671f360e0c5d38bad14b616b43db87d120722ea42e18c9b23c22c421c1c7b311fa1fb464287b311fa3e6c21789050b220e0a3f6cbbf14ca2b143f681fd10ed241655f891d1bf124065d99257162523f65ad8b61149216b447ccd7b15591ece0088ca104b10e0e03387b3070633a23d9c0670f6e33a43e884f92072362c58b8bc30a3e1eca130c26120ee0ac434348a78f322ea22c8c5ad0b52298a035c0670f6e16443e884f9207201aa43bce5f18e120468338ab88f670b5430e87b28feb1d044f240678ca6019c32a8bca8fdb03ac5d045c18962242a07cc0e5031d019e32b80670caa2eaa033c50721ba019a035cd8b16b901a62838e3280cf196432a8b5e80cb13cc722405b8cae47e200fc3c31901007610d917880231fb43fa84f900ce01a4032801d0022007c0358f330c920c6c02d8e7d217e36bc7c8890511f2031407c81fb01ce0e4c7158cbd1f9d01ae3f687f509f2019c7c8854480cf1fb40338daf11f9019e2e08917122607c43f6806b00ce36bc31489010fea13e4249842d087e016c40888f9114e21dc88d80e71c36363480145c18b821fb248bc7410fd9244e15187ec92130e841de482f81be3f923f6c9131a32016c3f688a71202129c30e85671cf91fb668c882f00b601ac03384370c6e123c644849509f224241a5836d0fda245a484cd1900b618dc033890100d20c4c1658e7d182a0cf430d88b7121130564808d1900b6245c30c833c905f046c417447781ce11da417c63700d601a403384b719c2123c41786051829346668c89011cc213b48ec8ff11cf9346685f84b11a3132f6119806b00d23f2c71285731a4d23f618d831700b601ac03389010fea007c27c84931cc2229c73e90bf087e343447e4c1586da0c4a35dc4f30d752cae1668e3e96030b3432b90b4813b027403a49958a3a439a4bac4eb1a7d24de11a8ea8917f1e6c3d293550e2a1c9c0b846ff868a0d9c85b89948dc30dbc1b8464d8c9a308c2c48bc48c9b160c2be8bbe8c57180c2fc85ff0c0a15cc6e6907c8ad70ac461d444d85aa0b3c550439b989e085c75642c38c560b0a1bec62f250d0b9629381dd0a890a261be91d284b31b841b7816e847f39241444125939a3ac40928155027632f475741258ad2480c00981250222352c2e641258ad2049441e85cc824b3ac4901801318fa051c948806d00ca0874059839b0ad622fc0af847508e215a410782bd1b16057c2588495002e193408d90e10d920dac12c8c8303820e5c16581670cde107c1fd8125047e0b940fd858722510b961728a6d150613b47f842e58dfe16ac37f8b9320120b9422687970f9e091c6b646ff995e2f9a226c4ef1be6091c60a42e5a0120b9427786a517b633542268fd085cb1e5c8cb87cf1ad908fe8048e7f060608fc6128a8d0da22e1a11fcb9306061f7c33293550e4e1bfc0fe823f05ca03ac4ba46ff8a6629ca11fc1fd24da2c04172412597261b248048125047e28c418191ad1c9a2bba11fce57047e2afc57184ef15e2162c760423f9cae2cac11f86a50b0e24da11fc9c70dfe161c0fc823e965728a451984ef1c311a963528b2a9c2f022c70b439d8cda0e72758c315107a3abe2b485cc9d57300c27d8c169a0f3d6c1e8464d8966193266accd501d6341a753c34706753a8e1d08ea29d4b43cc8fb4ea380c610a499a4ea195e611a21e0c44b00860f0274ec95b01f6151a625c05104112e56329865917290a6e0a88c4a849b076414d824c9d37)))) (q (q (ReplayFast.packedGroup 6 0x172c2e2892901650a9e18a800906ea086c27b8d6c84bf0d14816412d825a03dc7c4812d01ee18d4153836b025a0aec27b80df00124ab410990c51866045c21b825f2166118402b8503190a35d212fc437022e18d41b59257119618645c986090a12097c5768d75092a0b2c3a28da30fa207cc4198e571b0d0aee1b583491866084c8624175887213cc413412d825a0a9c1e182a724ae232c30c81750c7212dc0e085090575070608b836b0c6a1c2c74389850916110c8fa8313030215a40e083930b990a9e004891524fa02ca096c17510ee495c4658009059248ec1a485b10b8a43ec059834b118e06b40969041054d0f0e820817710350aee2c3858b13ca2afc23b8b9a854f17c416c8afb1199097e21f8509232105d631c817503df38dc63a4175a4ae00247c484f707960f0c2068419190a236410281ef04be10f401788ed11c61c240ba82a7122a0da410e85c5057507be29581ee91db321401781151ba9238e65a8e15186523661a4893890370b5c1b09041194a3f8440d41ef843600740c181ee825b231c09681cf035e086c93b412d859248ec46688c70b8a340c096472f910a1cba1bac63512810dce1b98375016511b61a4828c88cf13dc236846708ca0f0c579446d89ee10ec21e8af3079611b2466c28718960a2a465c58b11c522fe72b81f28ac718042b18492914f045407948778c72162c2c3929c90bf186427384fb21b52136278889090672af42c28ae28fdb2ae42c28acc8fa72b1c2c28af08f832e8c2c28bea8eaf284c2c289ec8e570b5c1b08fe320811c8632c8cfe8d4f0d84390447788ee1a9c5b8470d8ca64a3a383c6530caa309a33ec36b0165173e2778abc8b1f11046944531a12e297a250c4f7090912462758a5a886701ac0338071179a2efc58d8b610c162edc277843306522eb4478850b14ca16b43ef432986a2482427d816d06521fc2219c07116362d845628ba105aa09fe5df80670a6616a45e4424d89d210bc89b93c480e3182403384a110be01c41268495092214c421988f10a16242c38e80df1956163c3ef84ef04fd163e2d68a2288671f4c1a8860900ce05b43ab84330b5216b40bf8e2d14b914c61a8849517621d5c5d38abf0a16242c38e8bd2892312540338b5b16b237c425389cf155a173c52488f105920d245ab840506960e5446381491f31101627d82cd0c3a182490485391da21fc42988f56849b1d143e787cd0e6609341a88c130a1605b44268e32849b09345ad43d5a41225cc17bc34b0386231a126c24d11e2295a126cdcd22ca2d7a038c85f094201c43f6929d03b20b541a884950c3a1824202824d0e561f3c3f882f705ea40c43e0867d01fe083c1ea8b9c880b0b541a884950c3a1264202872b0f9e1fc417b82f520621f0433e80ff041e2ecc1eac4f907a910169388876849b34fc2d48b9e82d316a40f9407190be128430e87450f9e1f343998729114e0d4416a8c4121f627fc17a87cb210a059c0b4816d0b1e01c40ecc4f109de2e62038c1d9048a083c07f842b035213e430e8067119633fc2d4824d10661c1c386854b263a1244202807126be327408d91b48b1f1ccc8428067173640ec2c78bbc914f128442f87450f9e49c45aa85f71559217e250861d00d6019c5e08bb909de37e42d48bca909b0d443a287cf0e662aec4b18a0918da07c42718a5a8fa72b7455d467f8b5223b2271c245152912860358b1d162a138c57f4477894211da285c35123ce4d543e084f90a16304a29cc4fb0cfd142e0b38814886705b4275843289c72b7454d44338fbe4d543e543d58b623a5a1c1c28b243e312a19ccd0904bd09267f0831280d70e0c03584af1a39025e1b383450c6234b404b8c9a80d70e0c7c4806b1ca1025e19c8ca480d701ac7c4838280d7138c0358e610b2101ae271860900ce092404b82e91a5a39f41ea84ef0fbe1f0c3db93550646492c03584330a0e2aec0b88baa886734b42838a5a80d70ba41ea84ef119a2d5c285806a87ab2d6452e8901157a2ed428e857903fa22fc29c40978492138c304838300ce025c3e983d509de1f7c9aa884d05aa10cc2e78abb087213cc0f9851f048e217c19683fb1af910ce52d84f3086521360338b11153628dc21c84f322490f565d283d516251f4e0338b5715fe2ab46f8843909e63ef2035c60916b2273c25381c700d5025e459838311e22d5c55d8097114d10ce0338a2314b610e47de43d59b061f4a124c4e30c12019c47c88d906da34b464d88b709f216c473e816d09d61f7c3e18ce90ef64d543d085e10bca132c1968087049234e40f98bc303fa45aa124c5e1109a298c53082490af20f5421980450a7139f664d85c706da34b46508391118d236647c84e30c12019c730816d09d63a0c3ef935518260d2c45b905b00ce2b042e78a608fa70b5452e8abd03fa39f446c87d29d07019c54d8e8d146d39f652e8bb31d062af26fcc587132d23e647c84e389c63984483ca5f0b562ef2271cb5b120e18241c18067157e2ec47308a5f09de1f7c9aa84e31bf22e9c21c850b09e63ef458a450b9a5a0c54285891519c137e60b6926d1779138e5d884ef13ca37e42714e618706397632d8e2c9ca32efc1c1865b1ca216b47168a649ca32b145b0860b00ce2edc27786650e4e3d5271fc4ef132d025e28e861b0c12025a719c16d174d38b61a48c329c4b) (q (ReplayFast.packedGroup 6 0x49e8a68127207d15362a6854f0aa2466a2a6d1490a9a454a5d9ca9520ee48ea5d2c2c7070e096c7494937926e3b2474a822f223d24de8a0893722112e8e02b83d08a07328428147ef8162073a306c60d0fdd00ce01a803300012e4e68a8d9c876f180c1db4b73848e1b0238cc16d02fd14de30687c30f420eec29b85e119210cbe38c832e96af13ac5ec4b5589e213ac5e84453996e114c68c4b4580d62b1a412c82514192d0e2758b2c81df06842318c7701de03c438c4b3b81d629c24bcc4f112f123ce31f87cf0fa21e744794b1198fa0a3a22ac5e108a92bee010843f22412be663e8e9e95db12c44ac4ab58b5638322fcc5210b66251a19ac5f920ee0cd43434aa589d62fda54cd09714e928d632a8a3494b707ec82a4a579112088a51fc4ef1c19093e1fd824e947b0fa476c4a358b56271a515c31519c105ce01181728577148c15d464d8c1e490a2b1c5f50ac50496092864c9127174c4494927804a249a0bdc4f502f515ae0358bc080f7149403d4335866a15aa50ac43b156928260a58c36851b19a414780cb051927fe30792408d83195436047f98c2a1fe2479c60b11e5237e32f8cf68f1f139c3c744ed89da237a1bcc0b106f1226632a88989127198444945678c3a159a493c017124d14060cf850093974b1450a41db853a076a4abc65912ad1c163828ec2927b16a449e42dda16e0b724c2c0e313951c168d48705094629aa186c65d1ad60c324bcc4ef17bd0b4e27582d2924313bc51e490792e606142af48cb81be1aea43bcaa109322a72426c4f11be920462778b388fc70b343e047d3a0a22f9a26fc61d0c362d0a0bbc17709c2137c302914289c305dc2704173868e00ac00a82dd18e2094c0b980b28c5717c431542279e9a3cd4113906e8da31874552463b96761264592442b89e213bc59042b588560ad22abc557147e16a452145578b5616b45a2448b8b56309a22cd13f14da16ac5f340dd89de13c45ed407180e238742c5845900e21b4424580dd0c76472430e855688b3162c03884588f8313c407590748eaf0dbc8db46d180e2049222cc1d90b02116231dc0030b022c5a0f0c16d065901c6038891103c101c60f080030b1618e47c480708b8b1644483458789620c7210ec4f104390c3621f8d2883c30c347ad81f100121e6430980030c12162c2c381e117462c3c5cf8a590b8a2c3c82a8ab88b8b16ac033871d0e4e4d54332835f09ca364c5aa4587861a01e603c8b0283c30c347ad8b0300b207842c5830d1eb62c0c02c80090f32148c001820303ba45f42d885870c7612645dc8abd16262be45ac4587861a3d6c5818059040607742c5806703e20ee429180030c1245f42d881d90b0e25e40f98a230b56204203cc349059248ec2e28419051601e400e43658b561b420f0c6131b260d1426093a303c21f8c74983651241161e3ab84f10b0d1d5e58587c103e5161e3ab85ab0b0d1d5e3e98a348b0f161c3ab87d3943e1f061678cd48eaf091c64885e10d81161e54c897e861b0c340048798861b0c342c387c10fa621343ab458790ee0c342c387450f9e49c44c2858b13ca2e6c7fd8abe861b232c43b830c939f2c5424e8b2292830b34299430d92820d2418649858006162c58a430d801248ec2b682c90b8a0c341cc81cd0165258e254849d13e5250646588770006162c3a287cf24e2161c55f853116290e5e1ca8397039a24520a8c14b02a20e5a21ec6130a8210f2471cd1b11c524e627884ef15951586221856087870dec14480b28007000c14483c306f70dec2e38dce92030f242a1424f8a0e093a47cd04709f2391a476c5411b41238e11082a9050d0d76258835c90672f0c2d58a608e17158407945e78e5e00322bfc1bf0a1d158631b920088b32ecc5ce903d158110f622c8606865f321467d430d86960e1c9ea90fa83c715242a283cf0e31070630185e6821f101c082854881bb16042c589e680f70f142a14003838218e42bf810f0ac21fac31b80030c2600240f180f7087a037408b81150e1601ec1e283cd0a8232247f08419039e0cba03dc5430c02149400483e3122a12242e684f900f5037631b861300120aec2a183c5079a321418680dc8cfb0da433e47ed86d202ca385c0090e1315241e28c3c8bcf07842a2457f838218e40878009096e0f247c185490a8601542fd871918660d24260456d9aaa0024281d23b04721bd2245c00908ef47bc1e48f830a86149c5794375896215820e0c10f00060702186c2e506250aee2928de081bb32140178da1088632d406e41e38b162f1a0e0c1c1079a0f1418a811300123214398919f05ca46e20e0c3150a92150c0f186032379000e31c8003021d00761a484171b4d000e5818f5b00b20f241e282bb096e1fac001840711a9000e0048b031eb601641e28c850c26148c6448635232a36840018fef003a1cfc65285c5038202ca15dc009190a0c540898c591a9619f2153c5850afd097e64e8a7a843b03ac5b9415b945629b425a8a82821f043c092412d886e124a092c5870b163892087c12d021e0c5431a83610dea097a087c12d00120aec21e923b054e495c31a8b93025a0c540048375043a232c05981cd021e47b4186856d059604940ad80df08ee21dc30c85e71b4613c43f644778c3221dc6d188be854f0a9c21ec36b06d20f0e00480b2854f04b400482a70577) (ReplayFast.packedGroup 6 0x19c25e1c1e501892f0600a8bc290572f040be900c8b3720ac4e783430b3608ec118811d1c8535ce7fc8e3107d23fda5b9c3c90a91109e8a48427229d10ee2d58b7284ab095421d4d6d89ea10346b04d4b911200bc1008708924304544908d4b0441347632e84f5201533664b992670ae9248631b8920995b24545154c85a5a60054028870898830b6c7a7471f89821c7a60fc5210d812fce075831124a615d25a9c5ab1c490f36329865718090f161e283cd190906569268194968303ac5f84b3d81d62fba585c3611bf218d43954aab81d629ca521c1fb20490dc61a48370947f07ec5164a1b89de13c45354a1583f607ca4ffc4370a2635b2224c60b077611224cdc1f903f62672490c2db23f5084e1098a148e630a2c14781df1bd5177654381c7135515ee08b8730890716b424145378af614da2edc4bd0515120e0fe8c40889311242ed85dd090614f22a7d2d30a9d16e60fe860b0b710ede1f083b690ef13dc71d4827800e256a410c0b10b911c6681281f28c770d8466c45b98f6e35cc620455f805a3ce2202c5ad1a390c460b6855e85a73914595416f80e2101431d86550b521c6430a84f702de48c42dc82d30c3a2d04277831085a705bc38c84f70c2a48c4202863b0b72147c2d4865519ce0ee431f87cf24e213dc3058311200a0b4c3e28c9f059a125451f8b408b7305bc38c84f70c2a48c431d85a90caa10144cd416f8e323e240b7871909ee18ec2d4865524c616e430e8921062116e631d816f24c61c642d4865510ee38fc527416f8e32185431d85a90caa10144cd85b9068a05bc32545b98c7616a432a84050a5e16e430e8aa1168a128c51f45b98c7616a438c89ff09ee16a432a89970c7e339c7f987cf077210e43d788210b720fec41349ff8caa38fc71b8a2893372bac5558e3e90ef147c2d489ff0c7d1efe54a87bf0d911c6638c863b0b5235ea38cc63b0b52195449c899b10ee28fc550463b880a290c31d84f703e618549188b53059a423460f8cad067a037c2428a1a8c77290c0f9840517e6328431d87190f9d18ee321863f0f3218ea38cca430e3207ca542c1f109c5290e0f992631ca2290a202c7f7150a10141a48c890fa92a160f984050fee1f3c38cd27114b60d2459e84b5164e3e244788c3316161c6459944058fee1f3c9388e611bfa14bc70b8e2f1c1a13642d488bf0aae2a1453e8351080939863fb87cf24e239846fecf891ce61fdc3e786530c1640ec3cb84ef1bfa24e2739c52f117e155c2fb913e9cc31fdc3e792710f9a194c3058e171c5e398481d87971242142c2778a6a9cc314bc45f85570bee142c89f4e2f8fee1f3c39986530c1616b484589c703e60d7c5504e178fee1f3c329860b1c2e294c52785a9138d385e3fb87cf0ca6182c2d6908b138e2aca5a1c4ef1685383627584ef14ed241e4838e209b070eec6c14d13805605f219ac5b106692e263298b8891e72cac59c43119c1a0c4470b8cde8bab03ac1738535204d0c4630488f30baa174c1884a0595c628146928b3899d7344c0ca4cdf9c5e174c2ef8fe4866b15f466f41eb83d60cd22b0c02b0ac110ee2958cea803f10ec00f4e578cba48dc006865b0afd0ad615282b48ff312c43fc45bf89e616fa04bc097208102ae00980aa92ff25fc7064e558f660922728c1fb18d1391e24e8dce8f7f0d9c12988c70f7e12f271bc247156527fe67387cf0f9a0ee44ff4d31862a0d8437a46a7862a1a9a644c2c90cff4f5433f4893912632244cb453f9a6214fa115cd571aee08ac63c4395868a245462a83949b1b10dc2588d8c9c6717ec2a3445788ae085440c4dc58c0217ec6e24df9994a410468d8df89c4b16cc2908b72941b128c2548a0c878f0f3c1e3832e9c3b0aec2a24e15a31a3a724fac31513e938161258df99fc20c226fac38b233933ae16c8cea8c0b163c017860507c2124a3a7c437096218dc08991108e1710dc3a7908904261c2a6f5c361238937560fb918886e30db431883709ba70b541964dcf81d6351c7d6863c9b9b1fdc827855c83333f3484b416f86ce18bc86e819902dd36b680c85f691bf18cc46f4da3946e17dc51142498492376a6cecd1b21d9361e85883870675360e24e8214815702a40558dad23fa0312542ca850b522a0a6bec631062611e43444d75828a124a6b5ce051f8919de90f86769a7316c40b74d298cb634241304d1d83f231024aec0df1f05244e2be851f12ba244a68ac0491eb92a962778aa499ef13bc60e43f987760fe2674c4f117e133862778c168ceb182c33a4cd59e7e3e8c000420d97d2126c60b41838306083434341b7a54606dc0dc868881ab00bc06a80cf091920ae4158fbb1ce6047c8154cb7a5fe42ca644c5d5188131c62788dea96af13c45ab463b8c36187431d4c278ca6195c6084a0b89de282a5e0c0b12041273e6138bc11c790ede30283b692ff266c4e744498f8625fc64887a10891316694e92971cf5312e32990ea9883182c81146598cae19645bb4b898cb22e22175c2eb091d1e8e21787a28c570f843154c3d8b561b1a61bc4c31dfd309e6e9812902463e7a2f5c5cd05721bec2f580b297273bac68a8ee71725304e62a91c4978f0ddc7a583e91e7e00045e381871f55163e7b4858f005d03b606180ed0fd12f1e7e083e91f852f0e01583d09783491472a45038a0635522a7c4f7083d))) (q (ReplayFast.packedGroup 6 0x1a7407d80d3240a148c7b4412781a23a7200fcd651ad2049c00f81b12292256402b845b079248b461983491862480c2d741b1824e2564093914d01fa10642068f6722960f5c0d8813502090f5e206914b079213248668127229a111c81f8373074a03f403583d7109e3a048a787550972143c91281b90d424242264c127229a03f44ac8419081a3d9c8a5922b03630b9474f4127888e1184258812708c213dc0e79207035a06c437a8815097b084c65b4127a28e234c74f812721990dce1f5915085cb0fb41d284211e7a2a9a093c40b017600e407e80750d5a1abc97c874d12120ef48a4800b08fa1f7481f40fd823603f486683731d3e0b9435f81268917172c89e42e581fa433408d81cf1aca35a41b98e9f035e40fc08f8fdd1412024c172437382364df21a6d215207d06d623e914882531b6409840fd823603f49be8e9e81fb01b40e181291fba2fe4067811b01fa4244079804f0233061c7b340fd80da070c1a681291fba2fe4067811b036a471c08c808b06e603f21a6c06d03862fe42458f67069a0b5c0c381c521210d362458f6700da070c5fc811b238e0d32245c06d038604a47ee804f17f2033c08d80f288ab0634866444583124242215c487207d10768a3840b87ea45421ccce9f22920fbc8a8426787ee454201ec62d007a098c13391030d3244e21a6c18721210c0e23c903e85cb2b4489e4273831a3f72136c2e521c907666698cd10ce1037649c827304da03740ec842b0b12419c4bc426d8c2613941a683031b2611147cd865d1272402c50d826d18e209cc215897906ff0d7c1b5c75b0e690d362728f9b0cba369c1a48a1b1272184c6c9844504da31c40388dd4864b1974780426d89ca3e6c32e832501ba369c1a2826d0f32139447e8f9a864b24e4136827302de0c0c3cc884d1f3619742728f010cc60c9450d83471cde1112192c27308560b341368799109a25e42be88f68573139433188f90cf509ce7cd82b901ba197427282731e020c0c6c4893885733e6c32e84e51b4e09ce15c8349068a24e422282cf1436213484c87270fb2384413942b986920d1449c82b924ae31c215cc44514363ccc18180031ba909ce799830284c324144f080e3157109360c786130a920d241648671083a0a3a054c0a90af5063e2fd8ec50a8a150c20c9203081a003439792e100f9026e217893c807f00fc5c6809b031e054e1b391b72475026e0c7809b0dea0c740c788c70dea05240a9818f05922bd401f8b8d0136313c1a18f89167907b60b980b302fa094c70941bd838e336201fc18f037a0d2401f8c090307197427a8da6807f026c5a6803f185a0ca460d403f831e0d2432d803f18662fba01fc18f037a2bd43099231007e13d4604403f81362d340c785f70e4a1bbc38e93550ef603ac0c18263130605b46ae842f049a1664264837f0326067c211834d007d07ae273892a837b2bd46118c2b037a2fbc0f587b101362d3416a8c23031e2f141dd923b0b623394542912283d7492c57a809b14b62d320decc23185616a43058c1b01362d340c783491866196c61683510c4223c429c8c08831f063c57a860f01362d347c48b8d05aa306c2778a91131230ac42b82591859065627780e31a4a071c0ca418f95ea2a4461585ab0caa306c04d8b3d169a13bc871418b8ee2115204dc18f01362bd20c1c4ef1835026e615809b15221bd460d81831789026e04d8b8d0b56091c0fb89571dee2c240c5840a831f0da41b589890165060e04d8b8d062a394c50b412f9c920dec0f58d2d04c2060c18981bd03be12f4364409b8c6e32941228c2b05ae41041b083451a3618ec189831515ea026c09788c707322a4415e8d870b5609cc0f6871118c6492c5f7928305cd04be57a8315142e03fc82081670386038c17387250dba1bbc0978ccb031e12545f784e51695026e0fb8a911a06231a01fc03f01350ade6db816f1bed0ad60758b2884ef186c4ca90308473071c13b421f955628c20bfc2050162355a065c1c709f637fa058c0611f2e07ec51840619f2e2a32018c48b151d009e00c802b004e00b432f865d006e480c01880b10f120184065800d118222148e291b1010e211c6f385b52526098c2e682b9172e08e464788e5261e4d2c211871a81970064015802d07f632644c988a107ce040a058c65d0cb64e0c1118ccf161a087c3dc854b0d8a003442380b1056e02141fd935111ce264c031850f056a2392018c019240601f400c92030cbe00b474b8789006214a45ae40318032480c0168e951d2e1e2432e85fb0be63a6c1c380cb110a00c436287b9246e264c19285730aa20b240bf824714c13a6e74a8019240608c44234e97961a47cc10f4529841e14a274ac0192406040a5aecaff042e2d72323c5f30c8e040c3248159021d18ae013862b0b1d22ee33288bb132d336624d8cd89d2311d46e14e1ba4e21dac70d4e8d8ed649c481d85d589e217526e0c5ab1b813a0e07181c7244139f61a880ae9c370b8c2f28e1a9b7b16ac1238dbd278939ee001908a9ce701c426c4e618c16183c55f4e518bf207ca017c20103fe00ba019c03300e926364c68a449c8b018c0438421266d390e53681f7159938de001889281f32fdc5e889fd038e03e2718c0710c32265a717c60f1e1138964d5824713b9385e0f88dfd8c3a415439387d91bf301c431f4d7b881e) (q (ReplayFast.packedGroup 6 0x3c8a583a5084240fc01e83df00761b3c9a384030a422b0c36a84310072002c7ee80c300c6021c6b18d6722a6247c2db85550b1a16cc0a3910300821a4c0eb805d019a424202ec063001e452c043800b1fba030c1d280410d26074400290cd03664d1c56184b900ba45140d3835b063e4a8a02ec337238900ee007914b229240fc1d284210072002c7ee80c300c60014866808701fa041c1aa86a1253e0ba48a79091228a051c88180410076100c3b0869703aa30e489c403b81162e5c0078d65007500f60058fdd0186003c8a583a5084203f46b287510eaa4d1c9128403020e0d54350929f05d2453c848914501162e5c01dc91f09aa13fc19b86811a5100e681f9149001e452c0058fdd01fa3a7c01a8399109e1d543ac92250d6a02743f4400580163f7404880390076024c002819f001e452c0058fdd007a452403a8e45013e4c7402e894c807b00e401d800f22960014211819f010e11f4068903f244a017c01e83fe813f00ec002819f001e452c03a83411c89017645580fa807b02ec57c40398076003c8a58093228e0014211819f010e002c7ee914d00723a7c0c29091007a12e47f080a6807b4534007914b000a024c8a38423074607d4280403b813e002c7ee8093228e010c007914b01fa00ec81f803d1d3e017423e9149129a04e202ece9f228e00140e1800b01fa45340b2851107e6278a01ec03b207e00f489e805d22720a7c2e5915280bb00ec81f803d227a002c7ee818d04f23d9a01ec29705260a648a2913922a6023437d403b80163f7446780a3244a1acc04f8093228e03f401e403387ee0fbc0da914c800b070c007914b00163f748a78033229a00ec210914900ba02dc74f8035000a1ab497c848701f502de8a78033001e452c01d84212292121c053c00b1fba070c0af8b31012101768a6800b04ce3a7c02e80bd228d01760938104807700cc8a6803b04ce028a01dc03b22a6029c8a2819d006645348a7800f2296021c0058fdd016e3a7c01a80bb00ba34840648cbc816f00ec8a980a7228a453c0058fdd017e034c05b8d21197a06e406040d3a29e018c8a4805f085502fe05f848a816f453c01d9153014e45140ce800f2296021c0058fdd27a21a7c0698f670112011c0c292d32122098c0dc80b3055a0b0489e405d80ba03b201dc0b7007503b69598004816f02dc20c9146816f003c8a58087006645340539145033a0a9401c80a39d3e002c0518fdc807301741f980bb256600e2053c033229a003c8a5800b1fba024c8a3804308960e8c0538e9f07e600e40a786ae814f002c7ee914f016e454c0538090816f002c8a781c327aa245c04580890b2500ce019914f08ea002c7ee8093129a028e0c68c7d1ecd024e0058fdd083202460c68f66806700cc8a74075816e02ec57c8f66806711d48a4800f2296002c7ee8479109e00cc81f400f801e4334208803b81a63d9a019d227119d003e01d800f115e02442069147001e03f474f80b5006611d48a780d1244a1acc01ed3f522a100ce74f840d228e003c0058fdd01fa45244a680330d5a4b9497c87170146109c3f48302801f003c01dc4111ecd003e0058fdd08aa003c74f80fd229a00ec8a483ed154e1acc3bb86af0e9a1ab4972800b1fba10348a3844b074237641ed84ad078210a42bc827680770fec007803d229e00ec41490908077002c0c48fdc801f003c03a9236801f003c2069146801f45248a6803b207e0f940079150807745340058fdd01fa04ec8fe804d228e31d417f400fa2920e840058fdd0896018c01d808101fa030c049914f036605ac6ec83db014615343f480ed001e32f436786d705a244e43a6877903aa0f0449984ac82d7112c01d8751029f1d341de40938242489c3654075881a0ebc9168c9d087e01d40498e86807b3a7c05a803c8127453c0058fdd229a451c2258f9912a62c0c3f58c5920b205bc5d08be107e6144474f813b219901d60058fdd09ae111201ed14b229a3a7c0058fdd006a03f46b28d690822103c2068f67228e0fcc03a86ad0d5e06340c4873d25f21ae486690910242004481f8291012620ec0e2913d228a0c7c01e81ab06b619e48a9413982d601d2093c48702bd03460058fdd01fa11f406841198102002c7ee80fd018606a466182910022115207dc8cf207d034e005827281a3223c81f40c980163f740d981b9219a03060c29090817b0fc48a840398072001200fce9f01fa2a9c7b3859d06a616ba005c0bd0016007c7c5400b817a12540689147003e03f425b920d029e04e48668e9f207e02ec01c80d300ea002c35692f903361f7417480c10192359c0b7895b17422b1488185350439034e05e801f096e053c74f80d10839002e01c80bb01fa01d435686af25f21d343ee800b077d02f68a680bd003e193c62c8dc703f6209c88140bd803e193c8a68dc701be007c327914d1ace034c05e870518fe4bfc88182711ecd02f60689147229a273474f83f30072007c32787eb01fa0b246aa913d026602f481f82bb00ea049c3568c352121034e3f580dd216a438c165919f19150346068801f01f50346069914901fa033c068903f21221a8491281b1229a0f5c74f922b02310f5e35980fd07da2a9c20c8f6683630344848801f178206c49068119a19a106408c41b19aca35a4259862926c246342a085ae81a7015c00f8d651ad2) (ReplayFast.packedGroup 6 0x1d44e0812703e60f2472c8b03137e26ec304861900e2497c2d987cf0fe628d427d899d11e226d200fc1270126007c4df8091095e10dc64088c5020a2352048c093137e26c400f89b71366162404d8091064a26d2093c9b1024e0a8c4df4127894626da049c63902de049c4dd81f300e2495c4e0861919ce26c47a280931365049e4df861b03e6147c2d4816f00e247c481881f10f9e1ebc09389c1193616c42d08245194a26bc70c8a951339049e4df90310f9e1ebc0f9851f0b5201c430d91f103e2049c2d984e30b41049e4df861900c62672090c2fb063904661308342821b47342a241078b5639ca07ec2d7049103ee2918b0300b2080c0ee917c81db07cc2d98afc819b033494983e281a72c94567909714dd034615a8aa8819b0f8c90283b30a8d028e27a80a10146412410240c18c26407205ec1df1c95028605080bd014235b42a440bd82f2022c38440b79d162a3c0fb8af0814313d405080bd0042102410880b71b2502f606084f5017903260588d408183197427a8d61018217c419886708067266c01940c18142315474940bf816244a205ec01310ea4a6205bc66d0be248ca053c4f11b9d028605180a70042392c12b808d0141029e27a865d014e19c41998d60816b04ac6a940a78bde13d427086e3197a1732051c0a309ea0d1c32e86711b4e33240bb80a704a602ca053c5f1068e332462a8ea681472bec1a384f50cba135c33883470be2450c6ed8c152465028628480b28137162404d409f89f233e204ec0e501c62a72049c3b909ee01d44e089b70b521954305906d137e01c43fb89c70f9d007e03a89c10b52007c2d885b3137602744df80710126136204ec66f0cda19a431386490d22173200fc01f136e027403889bf0cde16a432a860b09de1edc1d6876d07f622944d889b3089e10b42eb842f1896269c4da409d80ea270200fc5a90caa024c00f83491335024e27789b6812313dc27a89b3136a026c4db407590060962031ca4103e50176300854108d500e603a8b2101222f743ae803917b615f456581fb00c6313c8854039807229ac59080910eba2f7402e89f11732160c039888904464df4756405d964202443ae803914d6017418d8a570009024601c8a6b17be2b2c5cc809100f22f6a048cb210b12419a031c06300eb3ccc02e406397ba2c84626875d00c627c42038b990b0601cc756406396421d74626805d0636001202ec06317c201c401d8b210c3a18fc3ea87ab01ba2f8c26c8bdf00ba17e45ee406397c200ec590861d007229ac565807517b6184c0318b6700e231a431f81f10f9e1ccc91884f5179e05b427186a280eb2f8401d816e80c72b2c01d8b2117c2385c01c87bf14d500ee5f0803b16ce41040b382d7194a0d8401c8a6b1a62231c4f881c31596018c5f192570c62346c72a40638006037434587f680772f84001803914d60c7c0208be300761fda02ec03914d601e46cb4047831e0072020c2c906920db4696863106f6231c0d9812f0bb500ee3e78acb0e6649c401c8a6b059e2c249e281f1152a0914193834b0dea0c542d1403981ba00e45ed85ad03f200ec5f08e3702dd00ee565803917b616b401d8be30ca603747998035164100e6565804100723ccc1318b990b062f744a98b031eb63a4401e80592526130432e90c5254a480c96887c9179d010601c82630082191c01e404180723ccc59090970e461c040fb875d189e09040028b9900e60c6c4f8403d9e66184c4a985231eb6370c2a9847a807300ec5f180dd17c200e400184d90b562f7a01ccbe1164200e47ad81f11bfa2b2a01ccbe116422f7401c8e1080772f7c4918acb03ee00ec1678b090e3a4d543cc91cf17ba0d2c2908d391b8100ee16f8b6680731f3c93883dc806b183c1ec4033935207dc4dc401f8bc61c62007c03f0eea1eec7fe400b9aa20b9a002c03b1d3e00148a3840b0066453c01d80390016034491286b3003d002e07e800b000a31d47ee9147229a112c4f0803b02c20434389800f229600cc8a7842307463a7c01a83bd0e961d2420088fb097205f48484033800a451c01d8e9f0072002c7ee80fd090e11d42408161229a11a422583f313c1001601d8e9f0072003c8a5800b1fba4544002903f08323d9c05a803307ee453423a914f08460464222403380163f740619151001200ec74f80fd154e1ab497c935f253e06a48a2914f122e1672002c039240a454400483a700763a7c00290cd035e121c23e80330c9e00f40208d270b3901068a2914f007248b48a9917d0d1a19e429182f1179a05bc2b5403da2a2002401d8005219a0aac2ce403b800a43344579291000a43341a6800b1fba45348a3844b001e452c1d18043000a43348a8800907e231f47b383bd0e964be40908189229e42440d983950a0a107a01cc005219a00e40d7800f229645241d2800b1fba03f490a81cf1d3e04fc01a914d05ca0fb47b380a108321d3441a9146807300e481f800f2296452401e884f00761b3c9a38ac3097201048a784c32122001486681ad02fa00549078373229901068a4800f22960e94210903f007a0f7c01d86cf268e100c2908ac309721b54218854b0072001486681b3008232f489c8683228a011c848817d0ffa0054015834505b9011e2d8800f2296002c7ee8d631ace13145b181890c460bb47b383fd008e15b49694041a292))))) (q (q (q (ReplayFast.packedGroup 6 0x1e40c7807b1a96369c09c82c9069205cc20d8dca808f48ec28182c919420d24309818f00f630cc6a58047063a03dc80585430836180430185f5051617ac1598173111904e691d8ca10ead048606e8e470071001603180a1000a046c00e831d0a050076002811b01422ba4001801d02422b8c0b08f89014607cc09c8ad68243018c050800502362ba40018abd095201cc1a4810f1e0a040c61984b6803b02845748003000a046c03188870c6a495c575801d0c262c0c7ad8523252208040ff923b0a06040c2d887f309f246546d081210c0900760508ae90006495c57587f70faa018c164834915c619fc0f94005936e02845748063000a054c0b78ae3160601c494881030039054e03183150a0500160508ae900c6001432f818f15c605840b7400580c60d244db8c330142371c5748ae50c3616040b48aa102d6085c31e80050f9a1ca40a988c702ae45a20a9c34b015e054c097416980c626dc164888712520c543f686f48143028408d937d02d105ae6268945152905a655e807302d1001637a8225000905a655e816915ca160c799839b154105a655e80631106254c18d849500ea07cc039907901ba00e40b4807915c505a62d4858907f1059618b837082732af406e80391cb61e8a050c741136d018e0508ae50272018c57486271d9904e60508ae500c62ba409c813ba0f200e209ccaa103e602845728139145204bc123806315d2254c2598abd02762bac1af87350f3e207c5718b031eb600f408291050f7104ee0508ae5110e1e6209cc0a115ca04e45718b030772018c5748523021a221c7ad865f12a612543138a2903e616ac32a86110982154c9498c49087a10b406e8c91007104e60508ae5145207e40f9806315d2028c56b8953092a3e2401c878107762af2050c0a100c62ba455e858302721f9a050cabd0b0607cc57186a5014240940bc812e82732294259803901ee01d408780e502c9028651482470a5e14840318ae90d4a15f46378d6b0f3616c42d987290e8e2bac09c8c9b1541018e514806315ca05a457185ad03e604ec32a85790c363d644cb81f101423fca0b4c07103e605ac0318ae50c3618e4514817702d21f3c31e84950f7905de16f816a82d31ebc39985210b56195430d8609025e05a42268247065a1f142d2816702da10b41fd84bb15ad05ae5758653145207cc0b585ab02f238c2031c17715c605bc92b817714522b8c575861900c505de443879902ee2c0a09dc16b00e2182451481f3025e16ac32a8ae302de18c40c186650f86265c39d87ad0bb204ea0c1c0dd1fe605ac57181f30a3e28a409782470b5613cc0c187b1049e16920c1c07103e61f443cf8d5f077233cc64f416b80e228a40f9812f048e2bac0b5861901ba3fcc0c18ae30b7e18fc0ba913b0f9d060e514816b01ba3fcc21c8aeb00e207cc2d581771f0648bc0ba849507f6317c3e787af208e2c0c572417981463fca0bbca2915d618e40f980710b560f2406e8dc71d8105ae0f985ab1ce62baa0b4c12f008228a464d85b10c36000c44381f3048e14842d087b10f6a1f4438a863d02d207c457382bd145601d42548abc82d3125431c8e671b8d058609780030a5e058464d85b1008228a40f982470d4a35aa0b0cae500062bac86487cf0f9a479c0b487af025e18244ba8d3f15ae037421c82b903e5057e02b8548829f184c918413b9c3221048e740fd86c203f209cc94721ea02ba097c12f029e2e02097c13b0272057c5be812f1eb5057e5ac85830e82057c4ea813902762d64039810f025e3a620afcab3029e2e0415181f102be04e45ac8f5b0b062df20afc13b007203ac0f8814f170204e45ac816102be2754087816580e638f20b0c13b01ee00e407581f1029e2e040afc13902be0ee42a4415f8276037401c8d3720ea0c648c5414f8276037401c8f9d00e2373c559413b82722acc09d81f103ee31dc52785fb1c5904ee55988a517022d642c5813b029e2df430d863d0f9e49c417380df1f0604e20a7c911027104ee09d82a3170104ee5ac84a913aa0dd409cc8db16f604e45c0816f027627540a784951f3a119c30a84f7002e00a416c8e3b022631443fc830d043615fc93b414f96f604e45c08b590b0a190c3e7815f16f6053c559415f956604ec4ea80df01d6128401c414f83f63ee209dc13917022d642548b7b02de161455981fb0276293c0208b830c3234ec5bf413ba11626045c187cf24ae18f430d8b7c82732dec7998ab316b21624582906716fd04be06e803903e21f9c3a08b59092a27542038ab301ce39b41dc8b0313aa01cc5be858313aa00e455980e701ee38f2093cded07d2378a04dd0431089024e28f86748123028c961407580ea007c049407580ea22944df40758c72024a00fc1f300ea270404d81f3003e02444dc401f83e6007c4da80dd1fbe2c0c2a189bb0a3616cc32e80a309ea26bc6d383490876267200fc9b71cb6037427d801f13722c0c4dd9015148d026e06e89b300ea270409389b70772026c4da84fb1b21026e4d9801f137201d44e089b70cba028c27a8da7135e0d244ce88711e6626b2049c9b703e6007c4dc809301ba26cc7ef80751382049c4df84b70c3201c492f87cf0faa1f343b58a350f56479c4ce834901360ee40c184568137186458189bb0a4216cc2ae8a47042e156c7be84f9135a0f4c6a789b48127) (q (ReplayFast.packedGroup 6 0x8c01480d508860b6c0858313037e0da40f4429785260f2407b42938056008c0148af3052e2f04149829905360a7214cc44305b600a46a282988527005401180290526063c2604297862a0a5a14ec02b002a341c2b0429783e20a5a14cc0c123790a5e16d802b002a00a40118af31a0e46f2149c613078a23b2148c5ab0d8106860d083c2830f002425b818681170024044808d01162154381884a8343328492b8f3306da0684004802506f6088468885450c06437c6be81878fd6061a13cc665216a1c9c16782e703ee295213bc51d0afa1012139cdb703f21b4a138ccbf198219c2133c6a5038e00ca116c22d0f19095e29f905683c309140f04253968a2ae40de8aba80a70f44029828e813b027437c424f8e864b4a123c1c71c9d089685b8472804f009c862421d85ae2e948514213a78a04ba08fd02f1cf2047c7e041e5961204ba0c4d06b234604dc80b4187811602248608f8f030e062480b4187a346061c8358301171e34520c3c0891f1e02348bd808b2182008c8d182e917161b3c99f81e5202e084c17e91b321a20a7465c8187226a487487e4213811643045c586cf0d7202247c780251a2a1f1c02482630fb63c120f2c08b218202240c48f8e82ef276c0bb89d7025e084c03a84ef148505de0bb891113a2087424a8f5b03e2148c0f2854282ef0874109816b13b208940bb89d71e66270c62781d7155e03dc10b8fe682ef091c0bb89df0c3e05ac12789d30cba13d4780821d092a05dc4ef865302d612bc1a481ef13a2267c2d68536849f087424a812f02ee277c27d90a4849314742414247843a05ac25780dc844b05dc4ef89d90b66276a10ec7e702d505de097880f02d61e644ec89db0a4213bc10980751486275c66b85b102ed084e0f782130b062762109c21313ae244403a816b0426275c4e887e712ee12542c189d916063d6c1dc8d0a842705ac2c4897682d705ac4ef89dd13b6002c097416b93ba01d40b589d703f601c469e85a913b50776001863e82d7277403a8213025e270c166861d02d612d44e8416b82d60772109c80f078505de79989c313b207bc10e858324d6267a007c51d14b607ec2be8d988017003c12785a90492091c399927100e201d40bb800b13ae2c242e881f11b722a544788245200e27f2005c24f0b5201c41249271048e003c0bb818f00ea01c431c83491866084c0f891890015084e1a4818f18660b2454a937d096e1fac724893682ef01d44d4899f161217440f880df08c61b4a007c0a3049e16a412482470ed618e4304800f1352089402389a30ec61b4c2ba4047814613dc1098f83079232da007c075049e16a400784b51f1227ca007c047060e05dc03887f70f9a479c7c4807501460924938800f03e20b9c3ba85b31efa2062007c3470c724df425b87eb001e06a41648936801f18e407b80711dae003c1078dcc849f01c432a86191c7d092630c80711f49091e3048a34844b28d44d24223a38a0c4a10dc0eb031707ec173885d03161c920f7c1ef13d108367318bf283df086c05785a9041a019c79989c5114a07bc4f0421b841a019c10d8223134216ac7998075006a2712111c20d043b3ccc023421b89de278a108c5a91c61083603a89eb00e2204c033820d13da196c3cc89e713c6186c25a8e3f13c216ac71689a0841b01c43fb86190f9e278c304807100ce12d471f8a3513c216a44d080af04030d240c78c3283eb07f42d6895683df250403a41e5877212ac03a41df83e2037c23141dd879207ba0ebcf33069e2dcc7c1804709824f8a0e8ce5f195506f607281bc8287050c9be41ad8bea06b20dcc4e923d506d66ba84b68363110417540db8ffa036a0d7c4e90c1906b62f68dc483530be46ce41a78f0e08320cfcdc90fd5066e18a91a28307038c0bcc4ef210105de32f85230c26222408688df0b1e0b5c31541738c1222ea0b5c071105d05a6584864d03e231ea0b0c1f71f01054e057815302c205a44e28b1301c60b9c39287950fce125411c416983e207dc1268a3682c327145898b1d16360c7428180e3146e07dc4b44153815e2c4c4548741163612d423b8b0e815f058452f8abf02d23ccc58a90970e4a1dc40b480af16b605ac5cd80a3123a2e9c5d881530ae905a60b5856b177e18640b487270fb2316492f4169957e05a458a81610a6105a60b981610b8a05a20b9c16b09e22e6a0b5c0af1f122d6a0b4c56b00ce3ccc7188bbe82c302bc5ad865f068e05ac5df8161118a2e6a0b0cbb1157e058458a80af16b605ac5df85f70e4a1dc407581530aea05a20b5c56b015e2d6c03887f70f9e49c455f8161162a32ac7c4891c82c302bc5ad8d311e662afc4f28bbf02c2198c4488f89173505a60518ba682c302bc5ad856b00060d1c32f84d9014630cc5aa40af957e05ac167856b02d22c2438e872902c23ccc58a862106a20bd410780af0636101c10289e50fca0b240718342815f05ac0b48b090e3a15ac7998b150e520d4444180af177505860b5816916121c749aa8161062e2fb448e8fd5034a03da0b0c56b162a42141228a9514be05845de416982d215ac7998b1506a207c416486c9152a31f412281e518da08a439a831b249634944f2416b863e15ac5df84330006174406f891d01c613dc24289e482d336bc52f416186fe15aa0a9c49b0fe904e68c38b3e80f332841a4923b1112) (ReplayFast.packedGroup 6 0x253c44d80e5018e24d2072c0e709362382063c069003e00f44a7889b0102185406389991cba065474188c9012e23ba063c083010e0404622403d8fce1d0406380e5007a12bc40b403d81ca00f427380870106042c26584cd0bc2311427c87e7010e02142578629127642a435b88d10b62375c39b87ad0b4e24ba085c08302031e14378818281cb1f9c24a88e10202039403a41018fce125407588e0818f1d040408881103a3ccc0ca88b080d3007c4b3893f0fce12542578741014200e441180e711c1007e034801f018d03f63a08074803f007c27a9044807b1f9c257887c803f020c0438081010a007c050896d025e25846eb87370e721eb43778ee10d8604ec21a401f8102007c4398f33114606543a0880c803f03f400f84ef010e021401e901f03e500f60418085232d007e79980fd0fce1974041808509ea34747808741069e0e341c7803d26fa313c0eb80dd01ee465c67a859b003d03f668e8f33010203f42d581f3118606543a0883081fb3ccc040883f108606543a087fe818f226c4b384ef00d2266432980830102183c06388670202199448786f10e2a24d40c980fd1195040643385ab131d031e06388f11269031e04180810d861ba49aa8dd7014623ba034c0830102031c034889b0d9a23bc6eb87370e720c8c37784ef0d86064c49a80df0d7603f430a84f32462219a07ec081010a20b41e4897a80d303f43a084ef010602040428075038e0644374935500d221cc19682d50f6621ba07ec6250106021c07e81010e82042c45280f7025a3ccc8549045013a13442678fae825b1ecc451410b81fa04043a080831bae1ce437781831e66201a080c081032a04043a0880d06d6375a080c6250106021c1a286ff215241148ad831b09a2133c07b881701d63eba034c36700d103f632e808301fa13cc28b900b208a1ffc42486f3030503f62778083010204040c980fd0dd90406312807f01c603ac40b885306360d2437040fd8eda492c3f3849500fe32ac17185e508a222b40b28852818f259c0638d1d10b1031e05087e7092a07dc06380830102037401c80eb0d863ea437640c78142020c04284f3208a3bdc09740ad83f205bc00192630b5a224c2778004814b0d8c3f78ec680bf1254385405d8c2a12dc3f58dba80ab01d49e2817680a3084c002404f87060a1a022c2dd1a260cfa01bd3d9051d008e0b78019800e185421b863703d200bc00c8023114a00dc0928407020500de2af86768047001c00c802f0c6e0d2421b86150046487c01b8045002a09ec02880fd03020b2439888cd118e1fbc6ef4045886e1854011802f0c6e319400c4037886e008c0f4861500bd008e00c8007086e199c017840700fa008c8ef82fd075211aa011c019000e10dc333802303d200bc01b802b080e00b432e85fb0cb6197c31b83490aee029483b83b1051611ac209873f00ba04b201bc65d0cb618dc86292a50afe3d7c096840700b9008e01b86670cba196c003801905d210dc1e983e1246e4314011846b08ca15fc9cb847d0502101c987875f132601f447286fd05fa108c06385e70f12221413e83891bce211c9a5931280470064862865d246e001c203807d05fa10642f34007803200bc0f48a2f18a2008c1f0815f145e0f8431b84370c2a487c69a800707563632011ca2f0c2a38ec1f186671bc9006600c84b1022610dc5768c5b0796008a00cc1e9086e185400c8045009e11ac35d86670a2618dc02f80fd1765013e0178019086e22f420c88d8808b0d246198019005e229409284370cce040c082846a803300bc0f48637069210dc30a8055008a005c00c804f08da47741468c630a5a02b40858deb062502b602280170692013c14680550c6e06c202fc0ad2475011608081e9008a33ec01784370c2a074c02f852d0aca48ea02fc05503d2011467d810106921854295805f1bc1074e02a8637008a0d240d8c4370c2a017c247410183d2011402a83490c6e18540d8805f88be19c2022c05523fa008c17484370cce1d9c450875f08ca011402f8101073e4e9c14086fd1716031c367869303a607543c493830f71040632e865b086e086408086370f1508663af807d0cba18dc174854b0446124c91b800d05fa4e5c3c488850dfa074c42382950431088e32e85fb0c6e11d4961800d05fa29342bb4023869233f40f48637086e118424786e7074e0f8c011815f8cb61974080c57f2189008e21b86150046114a02ac05501af015c149405d80fa4e2c0064055822e0d2402a8101114e005c027904123b901562798c9f08f23a3c67a402f83d2063c67d80d7005e045402a938b022e073c463402f869207a40c78cfb057600bc22e8da6805f07a421b818f018233ec017805d0692149c31b86bb11c62a5407e822280bb07a40c78cfb05760d2402e40d7822612c415d402f83d2063c67d85410a4a10dc060815f0d76035c650802e81af18dc06b80db1881057e02a81e9031e33ec1a48b8f0576017622f8da680ab13dc30a863703d210dc0c780c103ce045467d834900aa11ac02e8cfd078d01560c786150c6e07a421b80c103ce045467d8527237a03cc02a815e852f480c03e4293804603ca0f4c5ff1c590356170800481732eb40f78ac516c23a0c5db4023852604540158015004600a431b8297174602e419080d51cae005430a81150c6e0c8427b870b0056))) (q (ReplayFast.packedGroup 6 0x3ccc74480cd190a184c34881c1039e0e4c322810f0926471c20b8bc6839f0f8c23890c5018103363f381cf082e1d047998079042617342a48b030a86130406686010bea20847bb41cf9e661d041a785cd04da191403c81c126fa184c0e78b030a4615cc20c840d0bce11ea0e7c741069e411425784730b9a09b403c937d042603dc6428821039e094213ed271244507960f2800484f7128c24b8bd684eb31f4364415382a62a6a031c1f3145a16ac03181f30caa01c44cb8e310da2068457b406389de018a12ac1fd06320b0c6a1818f81ba063a0b9c00302e5093632b8c8683db07b429182d7060e197c3098ec51b41063e0fe818e844715f45214219828e4a442a34213808a0684103825883ff029c53841ed83fe09520f4c1d50f9e000c304879709b2195c08041dd894600e20eac1d5034201ac0ea828924ae077430d80030c861fdc25184a912be32b441241d58006190c24a87f703d2084c00c81ed03aa28340f784a71771084e0f480190006190c3fb8201094602bc0568a66840330640568a8883db25bc251891a83d3000c32187f7219d078631c8be5015a29ba0eac3151316399a0e9c615243e458492a846882fb09ec197417382e6174c2ef9348808b18bc1a290dd0c960d9c36683790a1a05f454080448393184c70a41b7958e0d44556401f803e1a3a0d8c01f1d45069600f8cc2832b464c51e91988313466476c83ed0311064e1a28553067506466148c1706522e1a0c7c5ad0bc505c60b8810083171f0c3d0807e82ef171c16285cc82e323fc12c415f82be29a20b2cbd102bf12d40758e0882772fec25a8bd4821718fc3e79271021604b64ae82e6821718fc3e7927116122d9407584b505ce21e40e44101975e04ec0808c110b16190c3e7879d0216301457081fb1f8a303a085c1011822162c09d86430f9e49c4085812d03e24154570412d82160404608858b0276190c3e7927115c2029c6928bd901de280a085c1011822162c09d8ae10216029c5b98bd882170404608813b03e204b45018ae10216302c30d80e31ee504b60808c110b1604ec32187cf24e22b840f88b0916f22cdc18a8b0a82172cdc29181011822162c09d86430f9e49c42a281f115c22c245bc810b18c62f62085c1011822162c09d80a715c104065708101025a3ccc59b82cd0fce057c58183b9095e2f6406e810a82033014096810120f22f620afc4b312a604b60968741140601cc6058583021e057c174839a82bf3ccc59b414f81ce386a09dc2a31822128c5ff412d980a04044528bd88217280c24f910682032b84223810116ae042a080c4470201042e5d783bb0b12062c0738a030216069459b410b8b1207ec44b8c0e82032f6457080eb16ae30440b7880b000621e466f863f0cc23a343e740e59bee000c15b408783e607ec6124085a16e07b2022d2a302fa005402240838106286403a860f010a28747c4808714222444505803f0a4216cc10089ab1c4a0a42043ca190b5201d40418f8902ee0b3c32a860f1416325c33283230e4e1cec0b889ab0692255c47882c903e228040f08286810b20e412c40839432020c4d585ab00ea37dc06e86550c1e19943939070810701d46fb80dd13f2286432a860f0692020c0f882e70e4a1c9c3b886650b522844309818f0ce21fac27a85751401020e03a8df701ba286432a860f049a28442d486650e4e07ec173407f8afa3cba034c0df1c5d00f62d58954803f00f400f807f1c2210d43cc80691232478c4b64069803e1864034408185f243ba034cdf9003d00f63e78069007a1ccc04188f1010e1ebc3878081010a1a5443185ad0ca1020e3d786eb01ca1a54041808103e61b0c49740e58106020444586c3124900f601e87ce810f3e24072403d8f5e1df4399808701ca1a5401e40e59116375c46e40878106021c32f834501ca1a544a58599186624ba072c3450cbe020c04389430b3230cc492406980d201e43098d93003e024403880870102106c7c640918ab20242063d04106c2231c6988d0280d31f3c3be86eb0106021c040806901ca04bc43981010692010447a8c4511ae456c063410190e649c437580830102212408081f705ce037c23180c6820321243878081010a07c413a85ab11d103963e780690f9e1ccc6eb801d0dd6020c040808509de0644196832b038e0b2c1a590df00e901a603c8068818f1b0c468406980d21ccc00f8609018e21240978a3511d1031e6eb808310de1f2c44f40698e6649c4041808500d2031c6eb8dd310dd031e4248873212e228a034c6130f5e1ccc0418087010a053c03486010a3617d4694803d0b4e16c43428505055e105484d40698e66020c042806910de374c43940698e66375c93886eb0106020445190550d8607c463b88d0807b07cc6eb88e8803f007c034803d1136021c041801f00d200f44a780c7126a16643c286f101021b0a063c01f00d200f44a784e70106021c040889b01ca266406381910dd21dec9aa84cb1bae18bc27c90a911dd031e034801f007a253c27380c7106e03944cc86150106021c04281c302021334265842d09f21444258862f1cba437434481b713964272080c01f00d200f40728999018e20dc44d877f0f0a492c39d8dd711de0d9c35388c9212e231c43340e5803e01a401e889b129e020c0438c450f0a1cec6eb8f8911dd031e00f8069007a) (q (ReplayFast.packedGroup 6 0x2469a887f1aad019e02b869c805b019c1548221002e00b430986110c2a003c09283d11bc631e41f183e91bd9019e15f80f4801f04b405c8741017205a405c806b208a1f9c257800f03de098427a806680d702e43f384af001e07ec29781ef0c22098407b80670cba13d467a8d1d1e024df41028e2b1faa3e54348838f024637a2033c0dd03f6019c71785a916322ed45cf8d0d1755003e05c87e7095e2a6c002800f00d602e4441852f03de02e43088153036e098407b8253015e071c32e8f791e020e3c7df415381724114057c52f03de13d4129400f839e02bc0078b1702a6003c5ce8ac101721f9c24a8067120603ac53081d11a3a2ea2007c0b900ce003c0eb82630316187c1a481dd0a4216cc0f28d1d1576073c0578e610b5222641d687df18961c3425f869b03560b2448981da83cb077400781cf044602ba0eec0b902d2075c0f980b903f607743d481e506961bd418b8b19066a48ea0f2c1d7031607cc0fd81dd0fe202e468e8bab1cca2ed20eec1f300ce49c47468b09173e3e245af418b817205a40358ac70c1e2f2c00780670b52062a0ebc1cf015e075c511800f00ce09da0ebc0b90fce12bc05c80270172003c03380af040a07ec2be824914b20bbc05c91291fb20c6c48241cf804e02e2007c00f00d613bc5dc406b8172009c035400f8b9e003c6f880b9004e02bc167866300fe07ec73a400f801e139405c86110dca028c248400f801e173c05c8027015e31bc3d2872703f215f413191af05ce08140e78aff04aa382a0e7c4e5208a02e2007c0b9001e05a601380ae801f139433180b918de003c3cd87291cfa41145564153914a02e2096cf33017305a42e780b900e2075c057816901ba077c09680191be504b60eb80af02d2037405c815303aa1f3c93881dd025a073a0eec5cf02d1054e0eb80af02d202e403881530c3a18fc3e7927103b9077e63481df1655077606e85cf17a63e0a0b4c0b903ba075c057860900ce081c0ea81a10f9e1f34938879723ce079430c820b0b56297451184b514b224441e484f710664014523816909f229247478134841702bc5da81f314c612d45cf812d83ee04b2103c0b9015e01c403381530c3a265c31f87cf24e2081c2d5909703e5081e5118da320aa32ac0ef8a5883cb2f2c2d58a6683bb075c03c80ae83af02e4304806702de07543e787d103ae1edc2c885a903e63a3400c8b9e83af02e46c485ce839f13bc52e41538026054a05cc0b903ae41040b38361158a073c5d68b0b062a07bc0718bb7038e37fc27c84fb20522f320ebcac5017207741a3865f03ae30cc5d041d783ae2c6c166827e83bb075c0578a651792147c56281fd16360b340358bcd0c42182c05c81cf175a019c7c48ba1085e03ac60341d7963601e45628a65039e2eb45db84e700ce2f242d580348173075c53280b900f210ca05cc1d714ca01e40eb8a65039e01ac5e68bb7158a2d845d6820d0172001c5d041d796c22b140e78bad176e139c0b683651791073e5628bb709de073c53281f701462d844ab85ab1791073e051807908662b145e480af0b5200645d080a316c20b3c0338532838b0714297806b01ba16241dd821b03e507160e28641007207144fb852f00d6004c5f881f31e662c9c52d9113048d0716009874117e106c63e981f28333048400241738cc219540b981f2831305bc06e897e82ef12740ee40bf935216ac5074095840a02fa009c09500f2004a09acf8306ea1c7c055406380e207cc0318931143d04662d5909903e502ae07784f708c60f2425e40a7893a029a04ac2130025022e77d851480a71a940f24025994e014a009c01306923324012836f118d009600981770692332470f80b2802701ec035810f002605bc045802509be182492f87d1012a2b6445f824c812b043c009816f0116137c035802524be1f442c5809500f605bc3048b2f0aae093204ac01302de01ac087808b004a31a459580df059a137c19e84b500661284721402582de137c00282a70049022e0358639092a404c62c84a3086e0a9c6408f99240a0df406f80ff121a04d40c440259506066459c401384b2326c1b6810f004a004c04a820b0b96022c18a80aa821f043c2e1923a821f495c45b8367040e1e6206dcd25160d03361b7868680f7141c27a807b12d5031603888bf0aae36b422c407b9b1613d436681c50c5e34aa037c07101ba1b4c55a8640804f3ccc013807900f6084c30987e7069e3a4403780cd037e208486285cd10da0312066c50f004d031603c802700de01ec3f3834f0636229474883e3189e043c23c8645038215242a18d11098203dc2938c85240e42cc337882b01b62f1c1138f4b03de08cc4e7406f804e1f9c1a7831b114a11bc03c807b1d220f8c627810f0c8a0704309865d0c0e03dc92e84f5071e0a0c1c68c85023201bc20f84d7178d01be2a080c4804f1d043f380cd00f2184c03d81c105020d3c32281cf004e124c2fe860104a21a42013c0cd069e0e341408f3300de009c6d3406f9e66471c0eb87e7095e098407b8f33019a0a047448079190a01ec0e081cf1b860d3c62782c7072614bc109815303de043c48a85c9032e105c1138f4b06ee33543fd8fb30542085c03781b083af03340eb8281870e0d3a0ebc34f00f6033430990c50d22075c3008251882e150a0ebc7e703ae01e403d90c501ee) (ReplayFast.packedGroup 6 0x2c2c01e81f7062a1ec4041924b21250116016803f14fe11fc0048b77008a300c0d0810120862d4c6064045805a00fc53f8adf0b5a07f4734402d94fe002440d8b7715be410c01681f5180500b65bb8f5b03e230342d589568013011401680090092013459a8c0317ae0b345fe805d059a05c4329806b8a66019e2d48c0c80bb09ec1dd87c080af1624007404d80920114016816f17a212d45fb4049808a00b4024816f165e2fdc0388013020231a43fb805703e21f3c54a87331f120914026405794f2004c0808619079a31a43fb8e3f0f9e09ac3998f89009b42145b84049808a00b40048b35180611fc8218c0d14b6492c32a85a90f6d0116016800908fe012459a82cd00f229fc821804504263e240808b7710ae3032022c00900f229fc5eb8045184e2cd416685330b563032022cbd701d601e453f89510c5e1e646068045007e2ddc29080cd0b6236f2024c01302021864329802d00f2003c0388049059a31a40ef81f702bd01260388b43165a28ec59984a3187900b60048adf02de2b6403c8a27153e00b4564800500260404329861d00e213b42d581f2805b004c0808f8912222ac43548ada80131d0400787e7092a12bc01680a1165a00e416687c107760022016c7e7095e03740078495009200b45648819038e009c56c83bb00e61dca016c00f005a1f9a024c7e7095e003c24a807513de272416687c10776009c4fe402d892a206412386d924e2053c6558b1e8013009c5fb400180ae00b4004866d00922c440004049828e00b2000c02d18fa00b402e8067029a05040ac8049009a000405a80490c2618440584001801232c465d826f00010136007802d0c2617a430886150bde2a34539821f07763314026869d091d019e024805d005a0024309866d0c2218542038b31051e37dc03380ae809301c4035812b009213e4009805d0b6200b43f9806d02b237ea036c6150b2901ae02e866b0cda019c03881d880cf00b430a814d01ed012630a800f02ee017401685e90bde0124033815902821232033c6130c22185425b8dfb01ca333202ecdbf001e00b4335866d00ba36d41f583e71b7636cc469894904e202e4691405d8c220174007802d0cd619b40338db307e236ec469815504e2348c0c68c7d1925019e01686130c2a4a5202bc0090b9900b62f4802d092a17bc035800f00ce0fb4036848f07ee015a036c12b0c2a18443f58487198e04dc6da4067805a019c623811d0256310c09b8c6080cf003c016849501fe019c63380f518f1019e01684950c2617a430a85ef0256123c0338c42805b01b463980bb001e00b4309861500da25c40048c5d18a608dc63c406d8012184c30a806d011a02ec6d281111bb902ee23a806a811b003c1fa806b00da11d46fd406d801e01b404680091b3e08d405d8d4c811b003c1f780091b5608d405d8d5680d717a42f780c90912030c00780c90212023403541098212030c309861502230e9c65381228213032400780c3001236941fb8daa81930424004866b0c2617a42f8866d0c2218542f780c902222f0420684db036a3dc41d3869d004a005c4158181024e347c65d81851a01049e30a8613022204242f785e90c2206d41d38ca70186048e11d82351aad04460618111001e0fd41f48009024617346f6822f046a35dc0ae8d56824700246d541118012366c11d8de28173063405c41098222184402e8009073a19ac3368109027e19cc1384111801e030c2dd88b50186002430986151b2a36cc1d38ca7046a3502061c111116a00242e68c79024615a40618c56824731e430986110249044630886150222047425b8c72805b00b463c411d8012317433686110c2a04ac62180cf221a337461f828f18a609bc3b1411198c2051409b85bc8213002409b8133073903d61f883f518e5032630886152431015e335866d001e0234946805702560762061c009046608c462e40bb80b20024309866d040a0d6420c8036817336cc20c8c9280db01b40168126811b0fdc1f98de280d737741fa8dfa805b00b41428c6a805b0f9c1f78c66801300b400481170226184430a818712290026035802d001217a42f8830f070e49da044c3930716320a035c02d041e0ba415e86130c221854035838707260c5418080891ba234cc677819d011a020c03a810903aa4c743ea86f70e0208f412181fb039612d44f9408d8cd619b4091811d18f201240ec4089805a01ac18083150726184c308800301060b2410280b11a2e336c091811d18a60124658406b805a36fc00182c90c26184410280c8805b184c16482050c2200b46df8d4100e202c2016c2c9027a0b1c00480b30172065c12c8613040a19ac33686110c2a0e1c1c9831d02360374007802d00e205dc6ab8cef1bf634cc6e88f53016e1a940a8808f06ae13f40ec8c79018602ec0d2402d801e184c16482050bda17a43088615016200b42e5856f161a20f44938c5307ea3522016c6130c2205fa004c613059200b40468089001234d40358d571b1e328c00982690346219443588610b66380a016c02d122902be0588cb0805b02bc33586130cda184430a80b9005a03d4950827101ca36fa07ac66d072e06fc45c88b4805b02bc05c802d0bd217c430885ef070e0c4c18e81591172123a05cc66d0c22044408b831d037502be01682c90c2618441028125045501ae16486130c22)))) (q (q (ReplayFast.packedGroup 6 0x13e44c380090cae010c0ad8d8509f6007401d80eb19d5010e0ea87cf0ed602b402184fb146629d40758e20808703740ea87cf0ed649c400186390085007e03080dd0026011c0ea87d70f2a1f3c3be876b24e21e7400181c30c7203d407f801f0087007401d82010baa136200fc0ad01ba18e428a80f903c21d94512885103f624cc29d8add01c20b9c2f282d10086007c1d18a4b0146131c00440ff81ba07543eb87950f9a479c3e792710c7203fc28a80f917ca2fac33d81b081ff007401d86a51ce103e624c851481eb037400181770117022c090801c80c3004c02381130c6e12c462884370366444443a806110ed03660bb800e80b70c5414b400795de001c041805b170e338407180f51ae1001e0038b4701f2016c0c88009087e2e1c61483510c422bbc06c84f30b82037c07240d981f22bbc02d8b8718522fa4075809589ea0392003c315000e04942818094800f001c07c805b170e2bbc1678c290ca625f432e806117d214cc27a8e7f00c70d2403a40618cba13cc0644007862a18dc08d8c1715de016c5c380f91852002406c820d02da34145f48437000e0ed40e98061210d016e05180f91852002402d8083182e06f47c48be880b72bbc00484eb13ea2d1c80480f9185225f460b8f891d562fa402d80630c42231c1a5880481f325f412c40f5859e038c17187250f2a1bbc3318c171d06071c0c1800902ce33e427c8e7f0a2a23c40d340e590124f140b3871d0d56137206dc653211d034e2528a0680b710bc6128e7f05e6093402d816720822d1c3108c4b0b2e2254577404f96a22e441a88c2e8003000402740cd800235ea064c00113fd0316000901a818700047bc40bb80020ce205cc001246102d6000888c815f00040f340ab800211ea050c0011a31026e00086de812f000434840918002364a046c0011a110216000921e80eb0004338406d8002181a035c1f315de470c2cf8e4c80cf07ec72140638692073462a808480bb13d40044059808e01e4038805d001e05dc0318f5b1606130402c8553077201ac033864280d7000427a830c80c7011c03c807100ba004c00781770c122d3c31e87cf0faa1eac035800503e628d4831806280d705dc0388013169e18f40908caf0faa1eac3e7927100e2004c30480d300da01ac7288ad480db2c9c51a8a3880d71f543d587cf24e201c4009821715323b7484b855d1675019e3e7876b24e21f440bb86090012085401c824d00ce16ac08c81f3059a2c9a033c01310be29d202ec0471222011c8f78639001e2dcc03883e300ba051c2a08b930b0e065202ec901008f003c02e806700d605bc4b1801300da1f3c9388db7191a011a035c16f00ba019c03580092026004c03687cf24e22814009816f10be01d2035c16f00ce0174009901300da1f3c938806b278a3b740518b0680d7019c009816f202601b43e780a300d501b63a2876e80d701740b780672026004c938807500d61f343a2406b8c7201ac4c2850b00e901ae06d816a80cf004c0b7808d00d601b427a806700ba121406f8edd1692155c40880710e0e1864363408d80d601b40b7805d001e1254251890b01be01c4479406d801e05dc035806700e20314009816f01462e240c4406b801e004c0b7805d011a338c0bb806b00d9023627b805d001e121406f800902de004c7c4808d094604bc60c892d02da2022046cf8901be05bc0098edd16922004583406b90be0022033c01302de0174033901300ea1d1403587cf24e2281203acb490ace284a035c34900d6217c048406b802605bc6db8ce300da1d143e792710ed6011c710806b001101b60b78b391d9e00e2033c01302de0174007806709ee01d40368b4880eb003c03a805d00ce0234048c8f100110236251885e80eb003c02e806709ee05bc59c806d8b160b4a033c0670b160662033c00102ee004c0b78ce3069212d459180670e8a1f5c3ca87cd23ce0f52035c0011d950176007816f154600040098af1000a128c02e834910be019e765800880bb004c57880050ca6187445f8768808f2b346558b22808b112400740418776003a016c0790122011c1e48f8301e2153a004c0450012010401681d500ba29dc03387cf24e2000c00791af02423e240974067808a001202ec045000a0024020802d03aa004c08086530f9e01e45fb8e8d003200ea022c041005a004c08086190ca6002400180451fe607cc71f82110b562b6403c8a26808b010401680130202002402281e901ba00647c48e0d00ce39ec5524045808200b40098101001207543e7866300ba011400c806700d62dd453e8721180101ae331865304223902033c041005a004c08086190012000c08581f1015501163318041005a004c0808653027608442d5804500f212d45344045808200b40048003008a2dc202ec0090c6e010401681d50f9e1bac00981010ca60b5c1b09041068a27d439581671fc20c4c0d490ef003207b409d821101f10116167816480833ccc004402d808a00b4004804100ba300c56f804516ee0b3c32c806b0106019c04d406b805a002456f80450cb22ddc02e8c03059224a4035874f17ad01ae167806a80bb01e4016404d9a8e012624b800e808b00b456f8009000241040b3836100f234c437288c71806020c27281c303f6038c30b82e6805b000456f800914fe00b401f8045194a025c60682450202) (q (ReplayFast.packedGroup 6 0x37da02ac00121d1014e000904280a3000444e404f80022ada026c0011551012e0008ad2808f00045944043800229ca01dc001150d00c60008a96805f0004434402b80023082014c00117e900960008a54804700045b6401f80022bf200bc001148900560008a308027000400a8b91003e002400b81f30046000400f8009183a004c00b81f3002a2e446178329168200645a8402382da488417b8808802b000400f80091f122fc40128c1d03e600540114025800207cc7c48b40804700045a88013185e007c00481f32082059c4fa8083183a038c065401f8cba005c1a484f500e9005e0008a93002e2e440f9801f000e39fc0fe800119ee255a00fc00103e6008c5a080171722004c6178c1d003e2d4402786210652002421f8094803f000400b81f300462fc45a08c1d002633a400f8b91185e0c5431b8113041a0134004865d087e05ec27a800f1cee0394212834b077247b4581821903920f8c6b9402386ea007e0008017172200040f98083003e0b3c07182e30e4a1e5438e8013185e307467b81c71d06002428584f312222d4402f8518803f000416780e305c61c943ca86ef002630bc5f88c1d0d6208340c1925b0012059c04f40178002307400b8ca520820d84125801f062a0c240518fe0803f000400b904102ce2a4c04181f301c6060c0b086ec802f07cc0008f8917e22d045a880a30012005673b81d08027004c03c821280270004043800703e6196c4c881c500263e245c88b090e461e8403f8799007d004e0008e2d1cfd000e32f82d700d900060018001005a01640018001005e000c009805903aa1f5c36e87cf24e2000400a846301de003c06f8055048e014200ac00310ea197402c800109824a4c0be4013800201e400181350001000e0018058801700a400a802b1241000e00081d50f9e49c406e800b002646bc0fb817305ce01e40ea87cf01ba003c0bb800300de3294820836101460c5470240138016000403c81d50f9e49c406e801300e218e4007870503fe195400b800316120b3c0f88f5b244607543e691e70faa1eac31c8a7514de18642908a470b663afc2ad84f9085a0f4c53d4017800201e400781d50f9e1bac03890410146059c5858315024212d40c189a28007182400187968017000403c81d50f9a479c3e7877d01ba004c31c860903e6005c0058107144a0c7c0f980050622002432e817b087e07046598a2d07c6291c27c8a7a802f07cc6bc8f031465002e0f9800500f207543e78609146a2884512802301460022001c071014e292c2d58b6a8003000c0218001002600c402340038086005c000801300e2000c26c84f7117e002c00f802501be038c24280be804b000445f80710fee1f3c93886a505cd007e0048047001e13dc03887f70fae1e540018f4701a60d2c05f8a2f090a21dc3a783e101e20c54054400b800201c402184d9002e22fc00787f70f9e49c430c8003003e028c25180250076174490980650015010e009800309de13ac0048c19003f01c43fb87cf24e2000400f403183aa1f4400187070c1200c43db401f8146014a00bc0710026010c000801f09e2136400b401f80e2000c5f587f709b2007c56640438002000c0ad85ab0361007e0018b550cba13943e7927114da46bc00f8b68800301c400980010006010c5f580178006003c0538af08003000c000801717ce010e00c8046802f0004001844703610006000804700e2003c00c81988003011c00b80430096002432e83490c6e10fc1648001056202d200bc0430096002432e843f0c6e0d2416488c70002005c3f780b4809701c427d8f470616002c1a58017118d010e06380468077000c0f991af151500965c285ab14a1008e24c87450fae1e543e7877d0ed6241a00fc34500e9000e00f863902de07543e787d70ed61b7400780030046004c05181770012360c01d8d3106c2231c42f81c30b2a393c4fd4003800613d432e8063003d000e0b781d50f9e49c40018f55003e05bc00c816f03aa1f3c3b5800f0012360c35e801316d62dbc2d48d2f1c61008e011801e800705bc0ea87d50006007c0f98c890692007e00f816f03aa1f3c0018025130207ca012c01f02de07543e7927103e628545848fb914a63e2459d401f82de07543e7879d0006004c2978fc5016e02b430c801f02de000c0ea87cf0f3a3f142d487cd23ce1ebc012834505ae32a440d8a3e804b186400f800902de000c0ea87cf0f3a3f142d4852f0c1225d4853401f82de000c0ea87cf0b521954938852f014638fc029401d89b6002200bc04713ea007400b8047004a007c0308047000603640cd402586d2381a00fc00f02aa125400e801700c2037400980470226000c0e1801f004a13e4045402580fa003c24a81c3009603146bf8563015603d404d8009070a0e2c00780030386010c0128194808707543eb87950f9e49c4029804312e63612025c38b060a19f469a8228803f052c0e68061008e000c86f919d00ee3ffc059887b10aa356a00ec315008d005e00e804702260c544fa801f002e0b648cf80891a360974127823e803f011c18a801d00c203740ea87d70f2a1f3c93881130386007c8de82cb013207c402588eb01a9026618a83490132238c6fa828e803f011c4fa8315003a0d248de820911c646741b4838b1876233200ec06101ba004c02381d50f9e1bac0e18639003e) (ReplayFast.packedGroup 6 0x2d43a9400781ce053c09440018006001c06e80011c4e00dc00e800900b201fc00c83150ca6025400786650e76004c005804e801f194c06e801d0069002600380dd0002389c01b801d0016003c014804f003e005402580050fc219940d786ef0f2a1cec02e80a30026013418a8083017205e4004925a80270d44012400f806e001c014800b01ba389c00e808a80030374000801703e2389c01b801d0042001c00540018056001c005800700ee005c88280130046013c01b801f0ca60144025801503e2389c00e8dc710b61f84016804d0ee2000458185231b0204341dc8215001d008e01f8007006e389c00e801300ee021c60f40179c4e007401b802301ba007c329800700621f843c18015000209dc01f802f1a8a00140258017009e0c44051863300ee02ec8874031805e351401b8023003e194c002805100960374713801d1eb600fc00b87e10f6e013c3c1872d062239f402680a30c6e012489384b7022606b405783c50a8d00be00380791eb600fc01b8023003e194c00a80dd1c4e00743e187ad002e004c03b803c802f001c00b802381ba389c0038037003a008c0fb80310ca601fc005808a8047001c005802f1faa037400e8957004500be6a180dd003a01a2004c4f90011008602f86650e4e0082016c04b003a371c02240298016017a012c2d5239e004a00ec01d000216a4009401d800e026c331800b005a00a402e80130b56010c012807f0e0a09f43f8801d09a600fa00ec5b30a96028c0058a4719da13e403e825f003900a6005802f00520092017c02d013600a4021803b0e0a2fca016c037005200c2007c0a30a46003c05083c5014e0eda010cb0900460b9a007c0a30181002e00b80030cbe00841a2800b001e0d1432f807500ba00b40158b00805b195c015803500dd003e00b8003001e00a4037400f8006003c02180298b56004a007c65f068a01d402e8003002e00840058cab00061c8c39287010ee206e42ba83b900821c1402480a9001e00040fb824116060222005c02b012a011c03a805d085e322c7d3800a8043197c31b82d7068a4104652906506c202041898115022e3d0c051808d0041002e00582e6803302dc0144017800600ac00c85b1005a005c07d8f5a802f00dc025809b002d00b601b8087007d006604d802b0006389c01b801f0ca61f7c3d391e7068a0054009802d003200fc13b8ca903820002016c34b06c2019200cc02b006e026c001804b002e3d6c05e8192802f000403c80410031000e4528003015a005a00cc01300aa024a00bc8a50056000c0008019002e2bb200cc0191c6a037c45284f7033e000c041802b000200dc0038f89005e017c2d68cff0b72014a00cc003114a00ac00080178772388c00940039f0622940018375000e1c7a001c0030a92118470e4003805a000c07480cf03c5002e0fb80168007000c013800b06ea000a005c003079213dc0018437003218dc02d80610a8e148c01f85270c0638cc009808308d647f407980370122369c08a800b01760e341c7838100e60c4c8d0824f04ca01c401885b31d090186260820301e60214333846a80b7000c02d843709ee058a02dc3cf0a91000e27b8002804327d4652821d014a096a001c003004241b416180d6804300ac010800301ae067c0418091006e017c0158019000210dc0178cff224a014e3c88239000900be01580df002a00940308d708043024401b805f0002000c00c843706ba03c41dc8021224a00bc02d806c804300dc02f80988007006421b9133090a11ac00090090106383c1dc8037017e16b401580530006146c01081fd0a7a1e943d08727209636c40584021805600dc002801f01b613e427d80210039014e01580010b5a00dc804805f018a014c00f8cff038e036c3c8897309f200741fd806a80a700dc02f8052818b0004002812f03fa0b3c6728012817f44cc00c80370062194c015803b0002182c27b84851c1e01c403089648133005404c8012804703ac01140b9800a35bc02540b781d6007a05acdb700ae040a059cf07186e39aa058c0e3003d0266000851f0b52026433a40ad80ae0002001c637000500260b38008801f0fcc007407380e6003a055c3f5001d02a61f8800e8013137400440a788120022051c43f0011027e14182248137004c2d58007002901b60648e3a80cb43540264053a24a0002015c09b00a603740098439192a037c0158663014624440328175007e0fec82387b124964f14036409b80a6028c000806500da003c2c489bd002500ae01b84ef005501ee3a0937c806f0b7c01b81a105be00dc799807b05be00dc1a48cc9078501ee000807b021e004c03c8053024a409201bc8b304b1003671582331f9d001e1a4809b05920034003828b006e328460988c7039a32f491d400d8692104420d80b900ea197465a800d001215fc3e4409b828e09d2003c007001e020c25b87eb26fa016407b80731c71001e00c82c9069223c40038e5d001215fc6198cb525d6104463e87c8800f1bd44638349063a05240ab8c330bfa316a000c001000d01ae000806a813300047cb409580020342041c0010105022e00082788113000409c4087800203b203fc001043d01f6000898c807f000401f4079800202c203bc001238501c600085dc80df0004555406d8002167a032c0011bdd01860008e7e80bf00045ca40598002))) (q (ReplayFast.packedGroup 4 0x81418d800301ee0c5c0028017003e041400d800d1fb202746db82570da50036000801d002a0c6c00180f7062e003c006823b161a3f4a00fc001002a0c6c00180f71fae003c897401d8002005418d800301ee38ac0078e98802f000400a8317000a1f9c24a8f530fc6002a009c001002a0c5c6d4401180020b2400a807b062e2f0c54a400b800a000c0334005800203f403980130fce004423c81431e0e00dc00086290c9203f403980050e82000c07b8e3d0016165427d805c802700043f3800501fa1d0424a800300ae009c6db81c7047200043c986db01fa1f9c24a80730261004600080fd0e82005418b80170fde0e249be809f00260e3c00480730722002c00880cd01660172009c0010e8203f400a801726fa0e4c0e1800301ee01cc00780130ae1005e00080fd000a00543a0800301ee005c4e78019038e003c71480ab023d006620b800a802f000404787e6802b0d3c000400d845a0032009c001062e004c7148de90466343c7db401380020c5c1c987ef19e20d0a005c00106360024799800301864114805800b013a2abc0078001006e009c2ca820504e60d44896400f8002015c0138db680170004004809720163c041c7831b000603dc79985cd1bd20d0c136820504ce3802004c0010be6192418d937d0002000c07b80270006) (q (ReplayFast.packedGroup 2 0xc6c00180f7004e48ec03d82c90022006400983431b6e003c0209159230608bc77640058002009c0008015063600143f38495001a00cc005807309e2099c003400d8002003400a82050636000c07b87e7002e003c055808f1c55005e0008015040a0c6c00180f7000a35647ec8db7031e1b4a006c001002a) (ReplayFast.packedGroup 1 0x400a831b000603dc3f38009062e12540028007006e48ec031807b0592004401c85b100260d0c04e85950c4201743c782f703d5001e0008005002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41254 : (runProg 6 (evenMask 217) (s41254,get4 s41254 0) p41254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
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
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h78 h84 h90 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s41254 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u90 90),Z7138,(R u1 Z4 1)⟩,⟨Z909,Z4881,Z909,Z909⟩,⟨(R Z1893 u38 38),(R Z5824 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2961 121),Z6708,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),Z7307,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5291,Z1114,Z1114⟩,⟨(R u107 Z2226 107),Z6032,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3256,Z6790,Z3256,Z3256⟩⟩,⟨⟨Z514,(R (R Z4486 u100 100) u112 112),Z7490,Z514⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨(R Z2423 u43 43),Z6250,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,Z6873,Z3512,Z3512⟩⟩,⟨⟨(R Z650 u78 78),(R Z4696 u117 117),Z7699,(R Z650 u78 78)⟩,⟨(R u96 Z1633 96),(R Z5570 u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u20 Z2675 20),(R Z6456 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3738,(R Z6995 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u112 112),(R Z7178 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5194 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5852 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z6728,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4313,(R Z7341 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5320 u90 90) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z6092,Z2258,Z2258⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4562 u112 112),(R Z7520 u116 116),Z550⟩,⟨Z1458,(R Z5466 u112 112),Z1458,Z1458⟩,⟨(R u57 Z2518 57),Z6308,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z4772 u100 100),(R (R Z7757 u28 28) u116 116),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5670 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2741,Z6508,Z2741,Z2741⟩,⟨Z3780,Z7053,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4192 u90 90),Z7221,(R u1 Z43 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5217,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5956,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6749,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4354 u117 117),(R Z7393 u116 116),Z387⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5358 u90 90) u100 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2308,(R Z6132 u28 28),Z2308,Z2308⟩,⟨Z3384,Z6830,Z3384,Z3384⟩⟩,⟨⟨Z580,(R Z4624 u112 112),Z7584,Z580⟩,⟨Z1498,(R Z5493 u112 112),Z1498,Z1498⟩,⟨Z2596,(R Z6362 u28 28),Z2596,Z2596⟩,⟨Z3609,Z6925,Z3609,Z3609⟩⟩,⟨⟨Z754,(R Z4798 u90 90),Z7814,Z754⟩,⟨Z1736,(R Z5697 u100 100),Z1736,Z1736⟩,⟨Z2851,(R (R Z6564 u28 28) u116 116),Z2851,Z2851⟩,⟨Z3830,Z7074,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R Z7276 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5253 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2177,(R Z5990 u28 28),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R Z6769 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z446 14),Z4403,(R Z7446 u28 28),(R u14 Z446 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5396 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2346,Z6188,Z2346,Z2346⟩,⟨Z3443,Z6852,Z3443,Z3443⟩⟩,⟨⟨Z596,(R (R Z4659 u112 112) u117 117),Z7619,Z596⟩,⟨(R u96 Z1580 96),(R Z5530 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2652,Z6408,Z2652,Z2652⟩,⟨Z3665,(R Z6957 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z845 65),(R Z4839 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R Z5772 u112 112),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2945 57),(R Z6621 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3874,Z7100,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3992,Z7145,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4885 u112 112) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),Z5830,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6714,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4290 u90 90),Z7313,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5297 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2236 107),Z6044,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3260 u128 128),Z6794,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4494 u100 100),Z7497,(R Z518 u43 43)⟩,⟨Z1388,Z5426,Z1388,Z1388⟩,⟨(R u107 Z2440 107),Z6264,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,(R Z6883 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z657 14),Z4704,(R Z7721 u116 116),(R u14 Z657 14)⟩,⟨(R u96 Z1638 96),Z5576,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u20 Z2682 20),Z6472,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3753,Z7005,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4028,Z7189,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z5201 u90 90) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z5862,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6733,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4324 u100 100),(R Z7356 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5325 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,Z6104,Z2262,Z2262⟩,⟨Z3339,Z6814,Z3339,Z3339⟩⟩,⟨⟨Z557,Z4570,(R (R Z7529 u28 28) u116 116),Z557⟩,⟨(R Z1470 u30 30),Z5471,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),Z6320,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z4778,(R Z7774 u116 116),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5682 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2777 62),Z6524,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3786,Z7059,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4199,Z7232,(R u65 Z63 65)⟩,⟨Z1041,(R Z5223 u100 100),Z1041,Z1041⟩,⟨Z2145,Z5964,Z2145,Z2145⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6754 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4363,Z7411,(R u1 Z402 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5374 u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2318,Z6144,Z2318,Z2318⟩,⟨Z3390,Z6835,Z3390,Z3390⟩⟩,⟨⟨Z584,Z4632,(R Z7590 u28 28),Z584⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5498,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6370,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3620,Z6933,Z3620,Z3620⟩⟩,⟨⟨(R u14 Z773 14),Z4805,Z7820,(R u14 Z773 14)⟩,⟨(R u102 Z1755 102),(R (R Z5703 u100 100) u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2877 u103 103) u117 117),Z6578,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3839,Z7079,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,Z7282,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5269,Z1082,Z1082⟩,⟨Z2186,Z6000,Z2186,Z2186⟩,⟨(R u126 Z3199 126),Z6776,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4407 u117 117),Z7454,(R u14 Z457 14)⟩,⟨Z1341,(R (R Z5401 u90 90) u112 112),Z1341,Z1341⟩,⟨(R u62 Z2354 62),Z6208,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,Z6857,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z605 14),(R Z4668 u112 112),(R Z7628 u116 116),(R u14 Z605 14)⟩,⟨(R u96 Z1584 96),Z5545,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2658,(R Z6412 u28 28),Z2658,Z2658⟩,⟨Z3707,Z6964,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4845 u100 100) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5777,Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3878,Z7112,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u100 100),Z7160,(R u65 Z19 65)⟩,⟨(R u20 Z918 20),Z4892,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5837,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6718,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R Z4295 u90 90),(R Z7322 u28 28),Z247⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨(R u107 Z2240 107),Z6060,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4500 u100 100) u117 117),Z7503,(R u107 Z526 107)⟩,⟨Z1392,(R Z5446 u100 100),Z1392,Z1392⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4716 u117 117),(R Z7741 u28 28),(R (R u14 Z676 14) u30 30)⟩,⟨(R u96 Z1646 96),(R Z5582 u117 117),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2725,(R Z6488 u116 116),Z2725,Z2725⟩,⟨Z3759,Z7037,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4035 u117 117),Z7195,Z35⟩,⟨(R u20 Z977 20),(R Z5206 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2093 57),Z5890,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3057 121),(R Z6738 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4339,Z7364,(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5332 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2272 107),Z6114,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3353,Z6818,Z3353,Z3353⟩⟩,⟨⟨(R Z572 u28 28),(R Z4576 u117 117),(R Z7550 u116 116),(R Z572 u28 28)⟩,⟨Z1479,Z5483,Z1479,Z1479⟩,⟨Z2573,Z6340,Z2573,Z2573⟩,⟨Z3589,Z6917,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4787 u90 90) u100 100),(R Z7785 u116 116),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z5687 u100 100) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,(R Z6536 u28 28),Z2825,Z2825⟩,⟨Z3805,Z7064,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4213,(R Z7251 u28 28),(R u65 Z67 65)⟩,⟨Z1049,Z5229,Z1049,Z1049⟩,⟨Z2159,Z5972,Z2159,Z2159⟩,⟨Z3124,Z6760,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z418 65),Z4383,Z7417,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5378 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2325,(R Z6162 u116 116),Z2325,Z2325⟩,⟨Z3425,(R Z6840 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z588,Z4644,(R (R Z7595 u28 28) u116 116),Z588⟩,⟨Z1566,(R Z5504 u117 117),Z1566,Z1566⟩,⟨Z2623,Z6380,Z2623,Z2623⟩,⟨Z3644,Z6938,Z3644,Z3644⟩⟩,⟨⟨Z811,Z4816,(R Z7830 u116 116),Z811⟩,⟨(R Z1762 u100 100),Z5762,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2936 57),(R Z6594 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3860,Z7083,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z159,(R Z4256 u90 90),Z7295,Z159⟩,⟨Z1095,(R Z5273 u117 117),Z1095,Z1095⟩,⟨(R u107 Z2217 107),Z6008,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6781,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z481,Z4416,Z7468,Z481⟩,⟨Z1359,(R Z5407 u90 90),Z1359,Z1359⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6228 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3458,Z6863,Z3458,Z3458⟩⟩,⟨⟨Z625,Z4674,(R (R Z7650 u28 28) u116 116),Z625⟩,⟨(R u96 Z1589 96),Z5560,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2662 u116 116),Z6428,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩,⟨⟨Z864,(R Z4861 u112 112),Z864,Z864⟩,⟨Z1832,(R Z5784 u117 117),Z1832,Z1832⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3882,Z7122,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R Z7170 u116 116),(R u65 Z23 65)⟩,⟨Z943,(R Z4899 u117 117),Z943,Z943⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5842 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3019 57),Z6723,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4306 u90 90),(R Z7333 u28 28),(R u102 Z292 102)⟩,⟨(R u7 Z1139 7),(R Z5313 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z6072,Z2254,Z2254⟩,⟨Z3322,(R Z6804 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z540,(R Z4511 u100 100),Z7513,Z540⟩,⟨Z1430,(R (R Z5450 u100 100) u117 117),Z1430,Z1430⟩,⟨(R (R Z2480 u40 40) u64 64),Z6296,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3546,(R Z6891 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),Z4731,(R (R Z7752 u28 28) u116 116),(R u7 Z707 7)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5665 u100 100) u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2732,Z6500,Z2732,Z2732⟩,⟨Z3764,(R Z7043 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,Z7203,(R u1 Z39 1)⟩,⟨(R u20 Z986 20),Z5212,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2115 121),Z5930,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4350,Z7384,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5353 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩,⟨⟨Z576,Z4586,(R Z7568 u28 28),Z576⟩,⟨Z1490,(R Z5488 u112 112),Z1490,Z1490⟩,⟨Z2582,Z6352,Z2582,Z2582⟩,⟨Z3595,Z6921,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z746 71),(R Z4793 u90 90),(R Z7801 u116 116),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5692 u100 100) u112 112),Z1712,Z1712⟩,⟨Z2839,(R Z6548 u28 28),Z2839,Z2839⟩,⟨Z3820,Z7070,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4227 u112 112),Z7262,(R u65 Z71 65)⟩,⟨Z1070,(R Z5248 u100 100),Z1070,Z1070⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6765,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4392,Z7438,(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5391 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z6176,Z2339,Z2339⟩,⟨Z3433,(R (R Z6846 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z592,(R Z4650 u112 112),(R Z7610 u116 116),Z592⟩,⟨(R Z1574 u32 32),(R (R Z5525 u100 100) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2633,(R Z6395 u116 116),Z2633,Z2633⟩,⟨Z3651,(R Z6944 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z4821,Z7841,(R u1 Z823 1)⟩,⟨Z1788,Z5767,Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z6604,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3864,(R Z7093 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4268 u90 90) u100 100),Z7300,(R (R Z189 u72 72) u100 100)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R u107 Z2222 107),(R Z6022 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3231,Z6785,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u90 90),(R Z4474 u100 100),(R Z7477 u116 116),(R Z490 u90 90)⟩,⟨Z1369,(R (R Z5413 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2401,Z6240,Z2401,Z2401⟩,⟨Z3501,Z6868,Z3501,Z3501⟩⟩,⟨⟨Z644,Z4686,(R Z7676 u116 116),Z644⟩,⟨Z1594,Z5565,Z1594,Z1594⟩,⟨Z2668,(R Z6444 u116 116),Z2668,Z2668⟩,⟨Z3732,Z6986,Z3732,Z3732⟩⟩,⟨⟨(R u20 Z877 20),Z4866,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1844 u40 40),(R Z5818 u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3895,(R Z7130 u28 28),Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3988 u90 90),Z7139,(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4882,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z5826,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2962 121),(R Z6710 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4284 u90 90),Z7308,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5292 u112 112),Z1116,Z1116⟩,⟨(R u107 Z2230 107),Z6036,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3257,(R Z6791 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4488 u100 100) u112 112),(R Z7491 u28 28),(R Z515 u43 43)⟩,⟨Z1376,Z5423,Z1376,Z1376⟩,⟨Z2425,Z6252,Z2425,Z2425⟩,⟨Z3517,Z6878,Z3517,Z3517⟩⟩,⟨⟨Z651,Z4701,(R Z7710 u116 116),Z651⟩,⟨(R u96 Z1634 96),(R Z5571 u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u20 Z2676 20),Z6460,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3739,(R Z6997 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4023 u112 112),Z7179,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5196 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6729 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4315,Z7347,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5321 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,(R Z6094 u116 116),Z2259,Z2259⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩,⟨⟨Z551,(R Z4564 u112 112),(R Z7523 u28 28),Z551⟩,⟨Z1459,Z5467,Z1459,Z1459⟩,⟨(R u121 Z2535 121),(R Z6310 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z6897,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),Z4774,(R (R Z7764 u28 28) u116 116),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5671 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2743,Z6512,Z2743,Z2743⟩,⟨Z3782,Z7055,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4195,Z7224,(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5218 u117 117),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5958,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6751,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4355 u117 117),Z7399,(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3385,Z6831,Z3385,Z3385⟩⟩,⟨⟨Z581,Z4627,(R Z7586 u116 116),Z581⟩,⟨Z1499,Z5494,Z1499,Z1499⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6363 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3610,Z6926,Z3610,Z3610⟩⟩,⟨⟨Z758,Z4799,(R Z7815 u116 116),Z758⟩,⟨(R u102 Z1743 102),(R (R Z5698 u100 100) u117 117),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2856 120),(R Z6568 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,Z7075,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4239 u117 117),Z7279,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5254 u100 100) u117 117),Z1076,Z1076⟩,⟨Z2180,(R Z5992 u28 28),Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z6770,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z452 14),Z4404,(R Z7447 u28 28),(R u14 Z452 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5397 u90 90) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2347,Z6192,Z2347,Z2347⟩,⟨Z3445,Z6853,Z3445,Z3445⟩⟩,⟨⟨Z597,(R (R Z4660 u112 112) u117 117),Z7620,Z597⟩,⟨(R u96 Z1581 96),(R Z5531 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2655,(R Z6409 u28 28),Z2655,Z2655⟩,⟨Z3666,Z6959,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4842 u100 100) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5773 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),(R Z6622 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3875,Z7101,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3994,(R Z7150 u116 116),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z4887 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5831,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6715,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4291 u90 90),Z7314,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5299 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u107 Z2237 107),Z6048,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3261 u128 128),Z6795,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4495 u100 100),(R Z7499 u116 116),(R Z519 u43 43)⟩,⟨Z1389,(R Z5427 u117 117),Z1389,Z1389⟩,⟨Z2443,Z6268,Z2443,Z2443⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z661 14),Z4707,(R Z7735 u28 28),(R u14 Z661 14)⟩,⟨(R u96 Z1640 96),(R Z5577 u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u20 Z2686 20),Z6480,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3754,(R Z7014 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,Z7191,(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z5202 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),(R Z5864 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6734,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R Z7358 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5326 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2264 u43 43),Z6106,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3341,Z6815,Z3341,Z3341⟩⟩,⟨⟨Z561,Z4571,Z7533,Z561⟩,⟨(R Z1471 u30 30),Z5472,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2548 121),Z6324,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z6901,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),Z4782,Z7776,(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5683 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2781 62),(R Z6526 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,Z7060,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,Z7242,(R u65 Z64 65)⟩,⟨Z1044,Z5225,Z1044,Z1044⟩,⟨Z2151,Z5968,Z2151,Z2151⟩,⟨(R Z3120 u128 128),Z6756,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4364,Z7412,(R u1 Z404 1)⟩,⟨Z1235,(R (R Z5375 u90 90) u112 112),Z1235,Z1235⟩,⟨Z2319,Z6148,Z2319,Z2319⟩,⟨Z3413,Z6836,Z3413,Z3413⟩⟩,⟨⟨Z585,(R Z4635 u117 117),(R Z7591 u28 28),Z585⟩,⟨Z1553,(R Z5499 u117 117),Z1553,Z1553⟩,⟨Z2613,Z6372,Z2613,Z2613⟩,⟨Z3632,Z6934,Z3632,Z3632⟩⟩,⟨⟨(R Z783 u32 32),Z4807,Z7822,(R Z783 u32 32)⟩,⟨(R u102 Z1756 102),(R (R Z5704 u100 100) u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6580,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3854,(R Z7080 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4252,(R Z7288 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R Z5270 u112 112),Z1083,Z1083⟩,⟨Z2187,Z6002,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6777 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4408 u117 117),Z7455,(R u14 Z459 14)⟩,⟨Z1352,(R (R Z5402 u90 90) u112 112),Z1352,Z1352⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6212,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3452,Z6859,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z606 14),(R Z4670 u112 112),Z7637,(R u14 Z606 14)⟩,⟨(R u96 Z1585 96),(R Z5547 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2659,Z6416,Z2659,Z2659⟩,⟨Z3708,Z6965,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),(R Z4847 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,Z5778,Z1826,Z1826⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3879,Z7114,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u100 100),(R Z7161 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),Z4893,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u102 Z1957 102),(R Z5838 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6719,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z259,(R Z4296 u90 90),Z7325,Z259⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2241 107),(R Z6062 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,Z6800,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z529 107),(R Z4506 u100 100),Z7506,(R u107 Z529 107)⟩,⟨Z1393,(R (R Z5447 u100 100) u112 112),Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6288 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3531,Z6888,Z3531,Z3531⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4718 u117 117),(R (R Z7746 u28 28) u116 116),(R (R u14 Z677 14) u30 30)⟩,⟨(R u96 Z1649 96),(R Z5583 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2726,Z6492,Z2726,Z2726⟩,⟨Z3760,Z7038,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4036 u117 117),Z7196,(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z5207 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2100 57),Z5894,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6740,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4340,Z7366,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u71 Z1171 71),(R (R Z5333 u90 90) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2278 107),Z6115,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3355,(R Z6819 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z573,Z4582,(R Z7555 u116 116),Z573⟩,⟨Z1481,(R Z5484 u117 117),Z1481,Z1481⟩,⟨Z2576,(R Z6342 u116 116),Z2576,Z2576⟩,⟨Z3591,Z6918,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R Z4789 u90 90),(R Z7792 u116 116),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R Z5688 u100 100) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,(R Z6538 u28 28),Z2836,Z2836⟩,⟨Z3806,Z7067,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R Z7253 u28 28),(R u65 Z68 65)⟩,⟨Z1051,(R Z5231 u117 117),Z1051,Z1051⟩,⟨Z2160,Z5974,Z2160,Z2160⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6761,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4384,(R Z7421 u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5380 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2330,(R Z6164 u116 116),Z2330,Z2330⟩,⟨Z3427,(R Z6841 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z589,Z4645,(R Z7596 u28 28),Z589⟩,⟨Z1568,(R Z5505 u117 117),Z1568,Z1568⟩,⟨Z2629,Z6386,Z2629,Z2629⟩,⟨Z3645,Z6939,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4818,Z7837,(R u1 Z814 1)⟩,⟨Z1765,Z5763,Z1765,Z1765⟩,⟨(R u57 Z2938 57),(R Z6596 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3861,Z7084,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4259 u90 90),(R Z7297 u28 28),(R u20 Z161 20)⟩,⟨(R Z1098 u30 30),Z5275,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2219 107),Z6014,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3211,Z6782,Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4418,Z7470,(R (R Z487 u78 78) u90 90)⟩,⟨Z1360,(R (R Z5408 u90 90) u117 117),Z1360,Z1360⟩,⟨(R u126 Z2380 126),Z6232,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,Z6865,Z3469,Z3469⟩⟩,⟨⟨Z637,Z4675,Z7654,Z637⟩,⟨Z1590,Z5561,Z1590,Z1590⟩,⟨(R Z2663 u116 116),Z6436,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3715,Z6978,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z866 20),Z4862,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1833,(R Z5785 u117 117),Z1833,Z1833⟩,⟨(R u121 Z2954 121),Z6660,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3883,(R Z7126 u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R Z7172 u116 116),(R u65 Z24 65)⟩,⟨Z958,(R Z4900 u117 117),Z958,Z958⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5845 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z3020 57),Z6724,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4307 u90 90),Z7337,(R (R Z294 u72 72) u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5315 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨Z3323,Z6806,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4512 u100 100),Z7515,Z546⟩,⟨(R u96 Z1439 96),(R Z5452 u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2507,Z6300,Z2507,Z2507⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),Z4732,(R Z7753 u28 28),(R u7 Z710 7)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5666 u100 100),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2735,Z6502,Z2735,Z2735⟩,⟨Z3775,Z7047,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4046,Z7209,(R u1 Z40 1)⟩,⟨(R u20 Z989 20),Z5214,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2117 121),Z5942,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3079,Z6745,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z339 7),Z4351,Z7385,(R u7 Z339 7)⟩,⟨Z1177,(R (R Z5355 u90 90) u100 100),Z1177,Z1177⟩,⟨Z2299,Z6126,Z2299,Z2299⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩,⟨⟨Z577,Z4587,Z7572,Z577⟩,⟨Z1495,(R Z5489 u112 112),Z1495,Z1495⟩,⟨Z2584,Z6354,Z2584,Z2584⟩,⟨Z3596,(R Z6922 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),(R Z4794 u90 90),Z7804,(R u71 Z748 71)⟩,⟨Z1726,(R Z5693 u100 100),Z1726,Z1726⟩,⟨Z2842,(R Z6554 u28 28),Z2842,Z2842⟩,⟨Z3823,Z7071,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4228 u112 112),Z7265,Z88⟩,⟨(R Z1072 u117 117),(R Z5250 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2171,Z5984,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6766,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u112 112),(R Z7442 u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5392 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,Z6178,Z2342,Z2342⟩,⟨Z3434,(R Z6847 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z593,(R Z4654 u112 112),Z7612,Z593⟩,⟨(R Z1577 u32 32),(R Z5526 u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2634,(R Z6396 u116 116),Z2634,Z2634⟩,⟨Z3653,Z6947,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z828 1),(R Z4822 u117 117),(R Z7849 u116 116),(R u1 Z828 1)⟩,⟨(R Z1789 u43 43),(R Z5768 u112 112),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2942 57),Z6608,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3866,Z7096,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4274 u90 90),Z7301,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1107,Z5287,Z1107,Z1107⟩,⟨(R u107 Z2223 107),(R Z6024 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z3232 u64 64),Z6786,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4476 u100 100),Z7478,(R (R Z491 u78 78) u90 90)⟩,⟨Z1370,(R (R Z5414 u90 90) u117 117),Z1370,Z1370⟩,⟨Z2404,Z6244,Z2404,Z2404⟩,⟨Z3503,Z6870,Z3503,Z3503⟩⟩,⟨⟨(R Z646 u78 78),Z4687,(R Z7683 u116 116),(R Z646 u78 78)⟩,⟨Z1597,(R Z5566 u112 112),Z1597,Z1597⟩,⟨Z2669,Z6446,Z2669,Z2669⟩,⟨Z3733,(R Z6990 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z879 20),Z4867,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1871,(R (R Z5819 u112 112) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R Z6694 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3934,(R Z7131 u28 28),Z3934,Z3934⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3990,Z7141,(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4883 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1895 u38 38),Z5827,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2963 121),(R Z6712 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4286 u90 90) u112 112),Z7309,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z5294 u112 112) u117 117),Z1119,Z1119⟩,⟨(R u107 Z2232 107),Z6038,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u128 128),Z6792,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z516 u43 43),(R Z4490 u100 100),Z7492,(R Z516 u43 43)⟩,⟨Z1378,(R Z5424 u112 112),Z1378,Z1378⟩,⟨(R Z2427 u43 43),(R Z6256 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3519,(R Z6879 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z653 14),Z4702,Z7714,(R u14 Z653 14)⟩,⟨(R u96 Z1635 96),(R Z5573 u117 117),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2680,Z6464,Z2680,Z2680⟩,⟨Z3741,(R (R Z6999 u28 28) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u112 112),Z7182,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5198 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5858 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z6731,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4316,(R Z7353 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5322 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,(R Z6096 u116 116),Z2260,Z2260⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨Z553,Z4567,(R Z7525 u28 28),Z553⟩,⟨Z1461,Z5468,Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z6312 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z6898,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),Z4776,(R (R Z7768 u28 28) u116 116),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5680 u100 100) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2744,Z6518,Z2744,Z2744⟩,⟨Z3783,Z7056,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R Z7225 u116 116),(R u1 Z45 1)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z5960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,Z6752,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z392 1),(R Z4356 u117 117),Z7405,(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R (R Z5361 u90 90) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3386,Z6832,Z3386,Z3386⟩⟩,⟨⟨Z582,Z4630,(R Z7588 u28 28),Z582⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5495 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6364 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3611,Z6928,Z3611,Z3611⟩⟩,⟨⟨(R u14 Z769 14),(R Z4801 u100 100),(R Z7817 u116 116),(R u14 Z769 14)⟩,⟨(R u102 Z1744 102),(R Z5700 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2858 120),Z6572,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3835,Z7076,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u117 117),Z7280,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5256 u100 100),Z1077,Z1077⟩,⟨Z2183,Z5996,Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6772,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4405 u117 117),(R Z7449 u28 28),(R u14 Z453 14)⟩,⟨(R Z1312 u28 28),(R (R Z5398 u90 90) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2348,(R Z6196 u28 28),Z2348,Z2348⟩,⟨Z3446,Z6855,Z3446,Z3446⟩⟩,⟨⟨Z598,(R Z4666 u112 112),(R Z7621 u116 116),Z598⟩,⟨(R u96 Z1582 96),Z5543,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2656,(R Z6410 u28 28),Z2656,Z2656⟩,⟨Z3668,Z6960,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),(R Z4843 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5774,Z1820,Z1820⟩,⟨(R u57 Z2947 57),(R Z6624 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3876,Z7104,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3995,Z7155,(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4888 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5833 u117 117),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6716,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4292 u90 90),Z7320,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),Z5301,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2238 107),Z6052,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3263,(R Z6796 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u107 Z523 107),(R Z4496 u100 100),Z7501,(R u107 Z523 107)⟩,⟨Z1390,Z5430,Z1390,Z1390⟩,⟨(R u107 Z2446 107),Z6272,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3525,Z6885,Z3525,Z3525⟩⟩,⟨⟨(R u14 Z663 14),Z4708,(R Z7737 u28 28),(R u14 Z663 14)⟩,⟨(R u96 Z1643 96),Z5579,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2722,Z6484,Z2722,Z2722⟩,⟨Z3756,(R Z7025 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4031,(R Z7192 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z974 20),(R Z5203 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z6735,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4331,(R (R Z7360 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z5328 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2266 u43 43),Z6108,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3351,(R Z6816 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z564,(R Z4574 u117 117),(R Z7537 u116 116),Z564⟩,⟨(R Z1472 u30 30),(R Z5481 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2556 u117 117),Z6328,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3575,Z6911,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),(R Z4784 u90 90),Z7783,(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5685 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2790 62),(R Z6528 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z7061,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4205 u100 100),(R Z7249 u28 28),(R u65 Z65 65)⟩,⟨Z1046,Z5227,Z1046,Z1046⟩,⟨Z2154,Z5969,Z2154,Z2154⟩,⟨(R Z3121 u116 116),Z6757,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4376 u100 100),(R Z7413 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R Z5376 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2320,Z6154,Z2320,Z2320⟩,⟨Z3422,(R Z6837 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z586,(R Z4636 u117 117),(R Z7593 u28 28),Z586⟩,⟨Z1564,Z5501,Z1564,Z1564⟩,⟨Z2619,Z6374,Z2619,Z2619⟩,⟨Z3633,(R Z6936 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u96 Z790 96),(R Z4809 u117 117),Z7827,(R u96 Z790 96)⟩,⟨(R u102 Z1757 102),(R Z5707 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6588,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨Z3858,Z7081,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R Z4254 u90 90),(R Z7290 u116 116),Z141⟩,⟨Z1086,Z5271,Z1086,Z1086⟩,⟨Z2188,Z6004,Z2188,Z2188⟩,⟨(R u126 Z3206 126),Z6779,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z464,Z4414,Z7461,Z464⟩,⟨Z1353,(R (R Z5404 u90 90) u117 117),Z1353,Z1353⟩,⟨(R u62 Z2360 62),Z6224,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z6861 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z609 14),(R Z4671 u112 112),(R Z7646 u28 28),(R u14 Z609 14)⟩,⟨(R u96 Z1586 96),Z5549,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2660 u116 116),Z6420,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3710,(R Z6969 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z856 65),(R Z4848 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z5779 u117 117),Z1827,Z1827⟩,⟨(R u121 Z2951 121),(R Z6646 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3880,Z7115,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,Z7162,(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R Z4894 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1959 102),(R (R Z5839 u112 112) u117 117),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6720,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4298 u90 90) u117 117),Z7326,(R u14 Z261 14)⟩,⟨(R u7 Z1135 7),(R Z5309 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z6064 u28 28),Z2242,Z2242⟩,⟨Z3320,Z6802,Z3320,Z3320⟩⟩,⟨⟨(R u107 Z535 107),(R Z4508 u100 100),(R Z7510 u116 116),(R u107 Z535 107)⟩,⟨(R u96 Z1426 96),(R Z5448 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2477 u64 64),Z6292,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3534,Z6889,Z3534,Z3534⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4720 u117 117),(R Z7748 u28 28),(R (R u14 Z678 14) u30 30)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5586,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2729,(R Z6494 u28 28),Z2729,Z2729⟩,⟨Z3762,Z7039,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,Z7198,(R u1 Z37 1)⟩,⟨(R u20 Z982 20),Z5208,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2102 57),Z5906,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),Z6741,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4342 u112 112),Z7367,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5336 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2284,Z6116,Z2284,Z2284⟩,⟨Z3359,Z6820,Z3359,Z3359⟩⟩,⟨⟨Z574,Z4583,(R Z7562 u116 116),Z574⟩,⟨Z1484,Z5486,Z1484,Z1484⟩,⟨Z2579,(R Z6344 u116 116),Z2579,Z2579⟩,⟨Z3593,Z6919,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R Z4791 u90 90),Z7799,(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2837,(R Z6542 u28 28),Z2837,Z2837⟩,⟨Z3809,Z7068,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R (R Z7255 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1054,Z5233,Z1054,Z1054⟩,⟨Z2161,Z5976,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4390,Z7428,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5381 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6168,Z2334,Z2334⟩,⟨Z3428,(R Z6842 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z590,Z4646,Z7599,Z590⟩,⟨Z1569,(R Z5522 u100 100),Z1569,Z1569⟩,⟨Z2630,Z6392,Z2630,Z2630⟩,⟨Z3647,Z6940,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R Z4819 u112 112),(R Z7838 u116 116),(R u1 Z817 1)⟩,⟨Z1771,(R Z5764 u117 117),Z1771,Z1771⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3862,(R Z7085 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,(R Z4260 u90 90),Z7298,Z163⟩,⟨(R Z1101 u30 30),Z5276,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2220 107),Z6016,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3229,(R Z6783 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z488 u78 78),Z4419,(R Z7472 u116 116),(R Z488 u78 78)⟩,⟨(R Z1363 u28 28),(R Z5410 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6234,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3470,Z6866,Z3470,Z3470⟩⟩,⟨⟨Z638,Z4676,Z7663,Z638⟩,⟨Z1591,(R Z5562 u117 117),Z1591,Z1591⟩,⟨(R Z2664 u116 116),Z6440,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3725,Z6979,Z3725,Z3725⟩⟩,⟨⟨(R u20 Z868 20),Z4863,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1834,Z5788,Z1834,Z1834⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,(R Z7128 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,Z7173,(R u65 Z25 65)⟩,⟨Z961,Z4903,Z961,Z961⟩,⟨(R u102 Z1968 102),(R (R Z5848 u112 112) u117 117),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3022 57),Z6725,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4308 u90 90),Z7339,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5317 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,Z6076,Z2256,Z2256⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨Z547,Z4558,Z7516,Z547⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5453 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R Z4768 u90 90),(R Z7755 u28 28),(R u7 Z713 7)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5667 u100 100),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2738,Z6504,Z2738,Z2738⟩,⟨Z3776,Z7049,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4048,Z7216,(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5215 u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 Z2119 121),Z5950,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),(R Z6746 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4352,(R Z7386 u116 116),(R u7 Z340 7)⟩,⟨Z1182,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1182,Z1182⟩,⟨Z2304,Z6128,Z2304,Z2304⟩,⟨Z3380,Z6826,Z3380,Z3380⟩⟩,⟨⟨Z578,Z4588,(R Z7578 u28 28),Z578⟩,⟨Z1496,(R (R Z5490 u112 112) u117 117),Z1496,Z1496⟩,⟨Z2585,Z6356,Z2585,Z2585⟩,⟨Z3606,Z6923,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4795 u90 90) u117 117),(R Z7806 u116 116),(R u71 Z749 71)⟩,⟨(R Z1734 u38 38),(R (R Z5694 u100 100) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2848 u56 56),(R Z6560 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,(R Z7072 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R Z7270 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5251 u100 100) u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2173,Z5986,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6767,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z4399,(R Z7444 u28 28),Z436⟩,⟨(R u121 Z1279 121),(R (R Z5393 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2344,Z6180,Z2344,Z2344⟩,⟨Z3437,Z6848,Z3437,Z3437⟩⟩,⟨⟨Z594,(R Z4655 u112 112),Z7614,Z594⟩,⟨(R Z1578 u32 32),(R Z5527 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2635,Z6400,Z2635,Z2635⟩,⟨Z3661,Z6950,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),Z4824,(R Z7851 u116 116),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),(R Z5769 u112 112),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2943 57),Z6614,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3868,(R Z7097 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z4275 u90 90),Z7303,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1108,(R Z5288 u117 117),Z1108,Z1108⟩,⟨(R u107 Z2224 107),Z6028,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3233 u64 64),Z6787,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4482 u100 100),(R Z7484 u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨Z1372,(R Z5417 u90 90),Z1372,Z1372⟩,⟨Z2409,Z6245,Z2409,Z2409⟩,⟨Z3505,Z6871,Z3505,Z3505⟩⟩,⟨⟨(R Z647 u78 78),Z4688,(R Z7691 u28 28),(R Z647 u78 78)⟩,⟨Z1598,(R Z5567 u112 112),Z1598,Z1598⟩,⟨(R u20 Z2670 20),Z6448,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3735,(R Z6992 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z882,Z4877,Z882,Z882⟩,⟨Z1885,(R Z5821 u112 112),Z1885,Z1885⟩,⟨(R u121 Z2959 121),(R Z6702 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3982,(R Z7133 u28 28),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3991,Z7142,(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z4884 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5828 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2964 121),Z6713,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4288 u90 90) u112 112),(R Z7310 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5296 u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u107 Z2233 107),Z6040,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3259 u128 128),Z6793,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4492 u100 100),Z7495,(R Z517 u43 43)⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R u107 Z2439 107),Z6260,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3521,(R Z6881 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z654 14),Z4703,(R Z7716 u116 116),(R u14 Z654 14)⟩,⟨(R u96 Z1637 96),Z5575,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u20 Z2681 20),Z6468,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3752,Z7003,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4026,Z7185,(R u65 Z30 65)⟩,⟨Z969,(R Z5200 u90 90),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z5859 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6732,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4322 u100 100),(R Z7355 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,Z6100,Z2261,Z2261⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩,⟨⟨Z555,Z4568,(R Z7527 u28 28),Z555⟩,⟨(R Z1469 u30 30),(R Z5469 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2542 121),Z6316,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z6899 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R Z4777 u112 112),Z7772,(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5681 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2745,Z6520,Z2745,Z2745⟩,⟨Z3784,(R Z7058 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4197,(R Z7228 u28 28),(R u65 Z62 65)⟩,⟨Z1032,Z5221,Z1032,Z1032⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R (R Z3118 u116 116) u128 128),Z6753,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R Z7409 u116 116),(R u1 Z398 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5362 u90 90) u100 100),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2316,Z6142,Z2316,Z2316⟩,⟨Z3388,Z6833,Z3388,Z3388⟩⟩,⟨⟨Z583,Z4631,(R Z7589 u28 28),Z583⟩,⟨(R u126 Z1535 126),Z5497,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2611 u118 118),Z6368,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3613,(R Z6930 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u14 Z771 14),Z4803,Z7819,(R u14 Z771 14)⟩,⟨Z1746,(R Z5701 u100 100),Z1746,Z1746⟩,⟨(R u120 Z2860 120),Z6576,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3837,Z7078,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4247,(R Z7281 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5257 u100 100),Z1079,Z1079⟩,⟨Z2185,Z5998,Z2185,Z2185⟩,⟨(R u126 Z3198 126),Z6773,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z456,(R Z4406 u117 117),(R (R Z7451 u28 28) u116 116),Z456⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5399 u90 90) u112 112) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z6200,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,Z6856,Z3449,Z3449⟩⟩,⟨⟨Z599,(R Z4667 u112 112),Z7622,Z599⟩,⟨(R u96 Z1583 96),(R Z5544 u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2657,(R Z6411 u28 28),Z2657,Z2657⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R Z4844 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5775 u117 117),Z1821,Z1821⟩,⟨(R u57 Z2948 57),Z6628,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3877,(R Z7105 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3996,(R Z7156 u116 116),(R u1 Z18 1)⟩,⟨Z917,(R Z4890 u117 117),Z917,Z917⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5834 u117 117),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6717,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4294 u90 90),Z7321,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),Z5302,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2239 107),Z6056,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,Z6797,Z3317,Z3317⟩⟩,⟨⟨Z525,(R (R Z4498 u100 100) u117 117),(R Z7502 u28 28),Z525⟩,⟨Z1391,(R Z5444 u100 100),Z1391,Z1391⟩,⟨(R (R Z2451 u103 103) u112 112),Z6280,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3528,Z6886,Z3528,Z3528⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4715 u117 117),(R (R Z7739 u28 28) u116 116),(R (R u14 Z675 14) u30 30)⟩,⟨(R u96 Z1644 96),Z5580,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2723,(R Z6486 u116 116),Z2723,Z2723⟩,⟨Z3758,(R Z7032 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4034 u117 117),Z7194,(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R (R Z5204 u90 90) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2089 57),(R Z5871 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6737,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4332,(R Z7361 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5330 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2271 107),Z6112,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩,⟨⟨(R Z569 u28 28),(R Z4575 u117 117),(R Z7544 u116 116),(R Z569 u28 28)⟩,⟨Z1476,Z5482,Z1476,Z1476⟩,⟨Z2560,Z6336,Z2560,Z2560⟩,⟨Z3579,(R Z6915 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),(R Z4785 u90 90),Z7784,(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5686 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6532,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3803,Z7062,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u100 100),(R Z7250 u28 28),(R u65 Z66 65)⟩,⟨Z1047,(R Z5228 u112 112),Z1047,Z1047⟩,⟨Z2157,Z5971,Z2157,Z2157⟩,⟨(R (R Z3123 u116 116) u128 128),Z6758,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,Z7416,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5377 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,Z6160,Z2323,Z2323⟩,⟨Z3424,(R Z6839 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z587,Z4643,(R Z7594 u28 28),Z587⟩,⟨Z1565,Z5502,Z1565,Z1565⟩,⟨Z2620,Z6376,Z2620,Z2620⟩,⟨Z3642,Z6937,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u112 112),(R Z4814 u100 100),(R Z7828 u116 116),(R (R (R Z806 u72 72) u78 78) u112 112)⟩,⟨Z1758,(R Z5761 u112 112),Z1758,Z1758⟩,⟨(R u57 Z2935 57),Z6592,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3859,Z7082,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4255 u90 90),Z7294,(R u20 Z158 20)⟩,⟨Z1088,Z5272,Z1088,Z1088⟩,⟨(R u107 Z2216 107),Z6006,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3209 126),Z6780,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z470,Z4415,(R Z7466 u116 116),Z470⟩,⟨Z1358,(R Z5406 u90 90),Z1358,Z1358⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6226 u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,Z6862,Z3456,Z3456⟩⟩,⟨⟨Z615,(R Z4672 u112 112),(R Z7648 u28 28),Z615⟩,⟨(R u96 Z1588 96),Z5550,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2661 u116 116),Z6424,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,(R Z6972 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z859,Z4860,Z859,Z859⟩,⟨Z1828,Z5781,Z1828,Z1828⟩,⟨(R u121 Z2952 121),(R Z6648 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3881,(R Z7116 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R Z7168 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),Z4896,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5841 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3018,(R Z6721 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4300 u90 90) u117 117),Z7332,(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),Z5312,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,Z6068,Z2253,Z2253⟩,⟨Z3321,Z6803,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),(R Z4510 u100 100),(R Z7512 u28 28),(R u107 Z538 107)⟩,⟨(R u96 Z1427 96),(R Z5449 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6294,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3545,Z6890,Z3545,Z3545⟩⟩,⟨⟨Z705,Z4730,(R Z7750 u28 28),Z705⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5664 u100 100),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2731,(R Z6496 u28 28),Z2731,Z2731⟩,⟨Z3763,Z7042,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R Z7200 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),(R Z5210 u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5918,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6742,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4344 u112 112),Z7377,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5338 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6120,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3372,Z6821,Z3372,Z3372⟩⟩,⟨⟨Z575,Z4584,Z7567,Z575⟩,⟨Z1487,Z5487,Z1487,Z1487⟩,⟨Z2581,Z6348,Z2581,Z2581⟩,⟨Z3594,Z6920,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4792 u90 90) u112 112),Z7800,(R u71 Z745 71)⟩,⟨Z1706,(R (R Z5691 u100 100) u112 112),Z1706,Z1706⟩,⟨Z2838,(R Z6544 u28 28),Z2838,Z2838⟩,⟨Z3817,Z7069,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,Z7259,(R u65 Z70 65)⟩,⟨Z1060,Z5234,Z1060,Z1060⟩,⟨Z2162,Z5978,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6764,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,Z7437,(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5390 u90 90) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z6172,Z2336,Z2336⟩,⟨Z3430,(R Z6844 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z591,Z4648,Z7608,Z591⟩,⟨Z1571,(R Z5524 u100 100),Z1571,Z1571⟩,⟨Z2632,(R Z6394 u116 116),Z2632,Z2632⟩,⟨Z3649,Z6942,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z819 1),Z4820,Z7839,(R u1 Z819 1)⟩,⟨(R Z1787 u43 43),Z5766,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2940 57),Z6602,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3863,Z7087,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4266 u90 90) u100 100),Z7299,(R (R Z188 u72 72) u84 84)⟩,⟨Z1103,(R Z5285 u112 112),Z1103,Z1103⟩,⟨(R u107 Z2221 107),Z6020,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3230,Z6784,Z3230,Z3230⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4420,Z7476,(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1364 u28 28),(R Z5411 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6236,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3471,(R Z6867 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z641,(R Z4680 u117 117),(R Z7665 u116 116),Z641⟩,⟨Z1592,Z5564,Z1592,Z1592⟩,⟨Z2665,(R Z6442 u116 116),Z2665,Z2665⟩,⟨Z3729,Z6983,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z875 20),(R Z4864 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1838,(R Z5817 u112 112),Z1838,Z1838⟩,⟨(R u121 Z2956 121),(R Z6668 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3886,(R Z7129 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,Z7174,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5193 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5849 u112 112) u117 117),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3029 57),Z6727,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4311 u90 90),Z7340,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5319 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,Z6080,Z2257,Z2257⟩,⟨Z3326,(R Z6808 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4560,Z7518,Z548⟩,⟨Z1447,Z5465,Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6306,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),Z4770,(R Z7756 u28 28),(R u7 Z714 7)⟩,⟨Z1659,(R (R Z5668 u100 100) u117 117),Z1659,Z1659⟩,⟨Z2740,Z6506,Z2740,Z2740⟩,⟨Z3778,(R Z7051 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4191 u90 90),(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),Z5216,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5954,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6748,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4353 u117 117),Z7387,(R u7 Z342 7)⟩,⟨(R u20 Z1194 20),(R (R Z5357 u90 90) u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2306,(R Z6130 u28 28),Z2306,Z2306⟩,⟨Z3382,(R Z6829 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z579,(R Z4623 u112 112),Z7582,Z579⟩,⟨Z1497,(R Z5492 u112 112),Z1497,Z1497⟩,⟨Z2586,Z6360,Z2586,Z2586⟩,⟨Z3608,Z6924,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z751 71),(R Z4797 u90 90),(R Z7813 u116 116),(R u71 Z751 71)⟩,⟨(R Z1735 u38 38),(R Z5696 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2850 u56 56),(R (R Z6562 u28 28) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3825,Z7073,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,Z7272,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5252 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2175,Z5988,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6768,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,Z4400,(R Z7445 u28 28),Z440⟩,⟨(R u121 Z1280 121),(R Z5395 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3439,Z6850,Z3439,Z3439⟩⟩,⟨⟨Z595,(R Z4656 u112 112),(R Z7616 u116 116),Z595⟩,⟨Z1579,(R (R Z5528 u100 100) u117 117),Z1579,Z1579⟩,⟨Z2651,Z6404,Z2651,Z2651⟩,⟨Z3663,Z6953,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),Z4825,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R (R Z5770 u112 112) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2944 57),Z6620,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3873,Z7098,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z194,(R Z4276 u90 90),(R Z7305 u116 116),Z194⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨(R u107 Z2225 107),Z6030,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3234 u64 64),Z6789,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R Z4484 u100 100),Z7489,Z493⟩,⟨Z1373,(R Z5419 u100 100),Z1373,Z1373⟩,⟨Z2415,Z6248,Z2415,Z2415⟩,⟨Z3509,(R Z6872 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z649 u78 78),(R Z4695 u117 117),(R (R Z7695 u28 28) u116 116),(R Z649 u78 78)⟩,⟨Z1605,(R (R Z5568 u112 112) u117 117),Z1605,Z1605⟩,⟨Z2674,Z6452,Z2674,Z2674⟩,⟨Z3737,(R Z6994 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z897,(R Z4879 u117 117),Z897,Z897⟩,⟨Z1888,(R Z5822 u112 112),Z1888,Z1888⟩,⟨(R u121 Z2960 121),(R Z6704 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3983,(R (R Z7135 u28 28) u116 116),Z3983,Z3983⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41254 ok41254)
