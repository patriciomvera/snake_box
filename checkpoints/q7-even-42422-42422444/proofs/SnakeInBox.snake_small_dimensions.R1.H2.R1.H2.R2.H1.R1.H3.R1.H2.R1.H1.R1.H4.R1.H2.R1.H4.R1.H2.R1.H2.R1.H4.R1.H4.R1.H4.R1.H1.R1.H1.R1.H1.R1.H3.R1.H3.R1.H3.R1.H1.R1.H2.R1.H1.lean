import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31243 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119852807553035) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1117012562409111592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1080987069898670224) (lf 1080980466318344268) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990128) (lf 936849887898239002) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 221195) (lf 109960491499584) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1053958868151468084) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 8855473108646722584676) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271902) (lf 999900283755282474) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013723795) (lf 1144034160575987723) (lf 12013723795) (lf 12013723795)) (node (lf 15235375299) (lf 125351037075510) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918370892693662) (lf 111059801817096) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3260715) (lf 111063962566726) (lf 3260715) (lf 3260715))) (node (node (lf 2214830101) (lf 8855392004271011168284) (lf 2214830101) (lf 2214830101)) (node (lf 114362699776136) (lf 1053959967663112256) (lf 114362699776136) (lf 114362699776136)) (node (lf 1925227) (lf 7305649324896429572116) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 1335431) (lf 116557292929076) (lf 1335431) (lf 1335431)) (node (lf 126455515504774) (lf 116553870131252) (lf 126455515504774) (lf 126455515504774)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 891813892027105312) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 125353386082368) (lf 253969) (lf 253969)) (node (lf 3557187605) (lf 1080983764853276724) (lf 3557187605) (lf 3557187605)) (node (lf 122610379350219) (lf 1103490769484300296) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 936845485422542896) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 900805692213231644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377215173) (lf 1053962166686400566) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095008) (lf 828744804203675660) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506497) (lf 14898937944) (lf 3506497) (lf 3506497))) (node (node (lf 4228128799) (lf 9150638988642703196188) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 1144037459110920256) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 7674755343157132083220) (lf 16175177963) (lf 16175177963)) (lf 3408241))) (node (node (node (lf 4630618117) (lf 128651921014836) (lf 4630618117) (lf 4630618117)) (node (lf 1925291) (lf 125351036977204) (lf 1925291) (lf 1925291)) (node (lf 1098995421161226388) (lf 8412697199984778100822) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 96768029491236) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 139646432968715) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752142490) (lf 1117019159478976564) (lf 12752142490) (lf 12752142490)) (node (lf 14832803997) (lf 666607517547266056) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 13289062470) (lf 3326223) (lf 3326223))) (node (node (lf 12416376969) (lf 1116978477548339228) (lf 12416376969) (lf 12416376969)) (node (lf 118210990497987) (lf 963880277192015936) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007331) (lf 91268860657676) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 14966841503) (lf 4295409704) (lf 14966841503) (lf 14966841503)) (node (lf 14027448523) (lf 954873077803089992) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 747680007421476886) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 188423) (lf 5100716039) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1144024264971190324) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 8486511200076538052698) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708437688) (lf 101166210547750) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805715081) (lf 1117009265149542484) (lf 10805715081) (lf 10805715081)) (node (lf 4362592289) (lf 128649974513718) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162959) (lf 96766150443016) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 999903577189843006) (lf 3211553) (lf 3211553))) (node (node (lf 87421711769747) (lf 1035913683047809052) (lf 87421711769747) (lf 87421711769747)) (node (lf 44535120453641) (lf 131948912148544) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074083391570215076) (lf 8191291194421656813580) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342681)) (node (node (lf 15100813457) (lf 136347495432232) (lf 15100813457) (lf 15100813457)) (node (lf 53331750395921) (lf 8265105225299742343240) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 999881586957287446) (lf 140203773452463) (lf 140203773452463)) (lf 85770967105564)))) (node (node (node (node (lf 548875) (lf 136348770959400) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1053968763756265512) (lf 15369281699) (lf 15369281699)) (node (lf 5839167571) (lf 1144031961552699468) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7674701303260138422298) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 116553870213127) (lf 1269899) (lf 1269899)) (node (lf 62125695639569) (lf 981902372551442484) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769417) (lf 9371999957110039068772) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148553160883421374) (lf 114360618450986) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 55530505150531) (lf 1035944469373550646) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018337) (lf 999873890375893000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 13288276038) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 8265105201110486532124) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291179273090748661770) (lf 1008926169741606976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 96766955749396) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359079))) (node (node (node (lf 1597579) (lf 117653515960331) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 125351036895284) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 9371909876321398472788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1108019663920054450) (lf 12349341728) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302673) (lf 126450682822667) (lf 1302673) (lf 1302673)) (node (lf 34638307680279) (lf 1035951066443415604) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 2007224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 11811881008) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 85765531271196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026937276696404162) (lf 1117015860944044086) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 6375596059) (lf 109955995041832) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 1117018059967332416) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974509) (lf 999880487445659668) (lf 1974509) (lf 1974509)) (lf 3506545))) (node (node (node (lf 10000343173) (lf 131948911951883) (lf 10000343173) (lf 10000343173)) (node (lf 11476967565) (lf 136347495432244) (lf 11476967565) (lf 11476967565)) (node (lf 48934106587207) (lf 8412724221582542372950) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 8191246171619522560036) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 1144024265844047944) (lf 3288473613) (lf 3288473613)) (node (lf 532509) (lf 1144042956669141044) (lf 532509) (lf 532509)) (node (lf 69825498701915) (lf 675614716802023432) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 13557497930) (lf 3277077) (lf 3277077))) (node (node (lf 12416458889) (lf 963856087936057372) (lf 12416458889) (lf 12416458889)) (node (lf 118211393151171) (lf 1035937872303685696) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 909828289194442764) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 53330676293649) (lf 126450682740776) (lf 53330676293649) (lf 53330676293649)) (node (lf 13893198023) (lf 1035937872303718472) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 909828289865531414) (lf 132507192090831) (lf 132507192090831)) (lf 3359103))) (node (node (node (lf 1237127) (lf 119855827861558) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 123151745384500) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 9371981937213971415130) (lf 135804653068439) (lf 135804653068439)) (node (lf 1941725) (lf 107763280150566) (lf 1941725) (lf 1941725))) (node (node (lf 14027071633) (lf 1008923973335646294) (lf 14027071633) (lf 14027071633)) (node (lf 1597507) (lf 109956263641142) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 936849886690279432) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 1144000075715313692) (lf 14698127515) (lf 14698127515)) (node (lf 48933166948361) (lf 981901273039798336) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 130851279847436) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 101553901283135817486237712) (lf 9150566955237920948296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762365821102) (lf 6051252716781923729434) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 954848888546885643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060220980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1117021358502264872) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 1144039658134208588) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 8191291202118238208026) (lf 679987) (lf 679987))) (node (node (lf 9887580933094851559428) (lf 117656804573248) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174686353) (lf 1053959967663112244) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 936849889374634032) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 1144039658134208523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042054213) (lf 981902372551442486) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 6051198665889813790732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473717) (lf 999910174259609674) (lf 3473717) (lf 3473717))) (node (node (lf 720662262378037388) (lf 8265123215508996046876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314768067) (lf 1080983764853276736) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245347) (lf 7305793440084505690132) (lf 131407546245347) (lf 131407546245347)) (lf 3539303))) (node (node (node (lf 7158066364012550996100) (lf 123151745187851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 136347495350324) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933972254741) (lf 8855446078252865290324) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 936836689329520672) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 128649974513675) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1144037459110920244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 16443277380) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 909834889216999492) (lf 3260685) (lf 3260685))) (node (node (lf 14429708439) (lf 954848888547082268) (lf 14429708439) (lf 14429708439)) (node (lf 1026937276495052932) (lf 1144039658134208566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806307) (lf 8191048000041778364428) (lf 6778806307) (lf 6778806307)) (lf 3342663)) (node (node (lf 10805829787) (lf 119852807651368) (lf 10805829787) (lf 10805829787)) (node (lf 5436465223) (lf 1117019159478976576) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 720658409657204758) (lf 69826572574827) (lf 69826572574827)) (lf 3473779))) (node (node (node (lf 11074117765) (lf 136347495333899) (lf 11074117765) (lf 11074117765)) (node (lf 96768433094796) (lf 963880277192015924) (lf 96768433094796) (lf 96768433094796)) (node (lf 48934106488855) (lf 8634103164865969160278) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 11006574628) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 128649974611979) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 109955995140150) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 7305631303900850290696) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 122058139484248) (lf 3277079) (lf 3277079))) (node (node (lf 101165137297544) (lf 1116978477548355612) (lf 101165137297544) (lf 101165137297544)) (node (lf 8486466154191170060422) (lf 1144024264971190336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1603336999258325028) (lf 12349177868) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597)) (node (node (lf 10625756967207516225552) (lf 116553870213160) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16040714439) (lf 7896161336625625464904) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 855766398478565398) (lf 140203907735759) (lf 140203907735759)) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 131948911968267) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 131948912148532) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 9372063002007264231514) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563640414) (lf 111061815083046) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675923) (lf 1144031961552699403) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 1035937872303685686) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 7305793433487435923464) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 909834882774548548) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 954848888547278876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 110514274869385) (lf 1053958868151468096) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012120989734) (lf 7231817312605183361044) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342687)) (node (node (lf 11208532131) (lf 136347495530536) (lf 11208532131) (lf 11208532131)) (node (lf 132505178595529) (lf 9371954905720602493000) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 7674566195271317061658) (lf 62129856716849) (lf 62129856716849)) (lf 1116978478823964700)))) (node (node (node (node (lf 1335429) (lf 109955995041803) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1144050653250650152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 1117024657037197388) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 7674593220167616217120) (lf 2007251) (lf 2007251))) (node (node (lf 9731940485) (lf 119852807749643) (lf 9731940485) (lf 9731940485)) (node (lf 3691405347) (lf 1008926169741606964) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 9372063014101892137072) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 7305793455477668479024) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 1144046255204073483) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926090784102505085681668) (lf 1117010363385823286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 7674512144379207122956) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424567) (lf 13959364688) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489035404) (lf 9371954881531346681884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1053962173196812426) (lf 1035951066443415616) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071986469458690250) (lf 7674737328758622568468) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 125353654517812) (lf 2483101701) (lf 2483101701)) (node (lf 1433771) (lf 116553870213172) (lf 1433771) (lf 1433771)) (node (lf 1531272257522401300) (lf 9371981933915436531796) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147447) (lf 10738139168) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 136348502523968) (lf 1695879) (lf 1695879)) (node (lf 12819259547) (lf 1117018059967332404) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 76974940848136) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 13154844740) (lf 3211535) (lf 3211535))) (node (node (lf 10134659209) (lf 1026906483658752028) (lf 10134659209) (lf 10134659209)) (node (lf 98530627489893313900199942) (lf 1117024657037197366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 7453205258689818394636) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 12819095707) (lf 128649974415400) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 1144042956669141056) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897103) (lf 6494001593950499291158) (lf 62129856897103) (lf 62129856897103)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 4295409671) (lf 13221798021) (lf 13221798021)) (node (lf 129754184581260) (lf 1035937872303685684) (lf 129754184581260) (lf 129754184581260)) (node (lf 103367511432038939215151174) (lf 9150639020528540401750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25233924214) (lf 96768163708966) (lf 25233924214) (lf 25233924214))) (node (node (lf 9731940489) (lf 139646433067019) (lf 9731940489) (lf 9731940489)) (node (lf 17114325167) (lf 119852807749686) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 7231862342004387381256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 891817185730150462) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 963856087936139292) (lf 50029725442067) (lf 50029725442067)) (node (lf 44535120453701) (lf 123151745384512) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 7674755338759085572108) (lf 130307497435301) (lf 130307497435301)) (lf 3408215)) (node (node (lf 15100813471) (lf 125351036977192) (lf 15100813471) (lf 15100813471)) (node (lf 62127843434569) (lf 8634031099575349706824) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994799) (lf 111060741341206) (lf 131407411994799) (lf 131407411994799)) (lf 85765396856839))) (node (node (node (lf 13490069641) (lf 139646432886795) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 981901273039798324) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 9150666047623862812768) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 999890383050309670) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403094675) (lf 1080983764853276683) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 1144024264971190326) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194702) (lf 7674737322161552801800) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457321) (lf 999906875724726340) (lf 3457321) (lf 3457321))) (node (node (lf 2214830107) (lf 1116978477548535836) (lf 2214830107) (lf 2214830107)) (node (lf 936859236700815496) (lf 981902372551442496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071983720075411622) (lf 7231844334202947633172) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145)) (node (node (lf 11476983971) (lf 1144030862041055272) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353681) (lf 9150666034429723279432) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 7453250302382673575962) (lf 132507192107185) (lf 132507192107185)) (lf 9060220968))))) (node (node (node (node (node (lf 286725) (lf 123151745089547) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1080987063388209192) (lf 1351717) (lf 1351717)) (node (lf 8855446076609906933904) (lf 1117009263874179148) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919390896) (lf 101165405241370) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 352267) (lf 5100797959) (lf 352267) (lf 352267)) (node (lf 35737416622121) (lf 1080980466318344244) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332425) (lf 9371981942711529554020) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243271870) (lf 12349423658) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 1026943867054456843) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 126450682921014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371950412022486253726) (lf 936823495189987336) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309867) (lf 936857580050448454) (lf 3309867) (lf 3309867))) (node (node (lf 1946329101) (lf 9150539909450900865052) (lf 1946329101) (lf 1946329101)) (node (lf 1663051) (lf 1080981565829988416) (lf 1663051) (lf 1663051)) (node (lf 61030076801099) (lf 738671708655091732) (lf 61030076801099) (lf 61030076801099)) (lf 3457381))) (node (node (node (lf 1597575) (lf 116553870114827) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 117653515976756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 8634040113371674230868) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 909828290536620064) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 125351036977163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 29140480991253) (lf 1117012562409111604) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350171) (lf 134699301928968) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 8191291214212866113584) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 85767007567900) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 1117012562409111606) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714698912) (lf 6051225687487578062860) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3547567) (lf 1071978764487606360) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 1035953265466703936) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 936830092259754004) (lf 15906726117) (lf 15906726117)) (lf 3441009))) (node (node (node (lf 4630683653) (lf 128649974415371) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 126450682822708) (lf 15771984035) (lf 15771984035)) (node (lf 9003002017000365523092) (lf 8486484176279750525014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 12349374500) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 963880280480464968) (lf 1187857) (lf 1187857)) (node (lf 12752076954) (lf 1144040757645852724) (lf 12752076954) (lf 12752076954)) (node (lf 1008927827197329564) (lf 81372987424776) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178773) (lf 936859785516154954) (lf 3178773) (lf 3178773))) (node (node (lf 10805747849) (lf 1144000075715215388) (lf 10805747849) (lf 10805747849)) (node (lf 118211393167559) (lf 981894675969933376) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772442819) (lf 7453250294686092181516) (lf 15772442819) (lf 15772442819)) (lf 3490125)) (node (node (lf 1318945) (lf 116553870131240) (lf 1318945) (lf 1318945)) (node (lf 14027448519) (lf 963880277192048712) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 93468555034646) (lf 69826438291503) (lf 69826438291503)) (lf 3187075))) (node (node (node (lf 319495) (lf 5100716043) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 116553870311476) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 8855446081551400173658) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708437688) (lf 12349390886) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456905) (lf 1144030862645379156) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 131948912050230) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862871) (lf 882806691161735176) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 12751405118) (lf 3244321) (lf 3244321))) (node (node (lf 10671595675) (lf 1053928081825726492) (lf 10671595675) (lf 10671595675)) (node (lf 48933166964745) (lf 136347495530560) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008066820014244) (lf 114358605185036) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359067)) (node (node (lf 1008894837821505680) (lf 139646432968744) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62127843418129) (lf 8634040106774604464200) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 10067050518) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 85770967187484)))) (node (node (node (node (lf 286739) (lf 139647037456424) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1080990361923141672) (lf 15369281669) (lf 15369281669)) (node (lf 6107603027) (lf 1117015860944044108) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 107762474844186) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 116557292929088) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 1008923970718318644) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691792317210438565960) (lf 9150666049822886068324) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162371) (lf 11409227818) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509573) (lf 1144037459715145824) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042021443) (lf 1053958868151468086) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 9127526408) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 122059079008326) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230805) (lf 8412679153700431380508) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233317385788735498) (lf 1026940568519524416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 101165002588180) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408231))) (node (node (node (lf 1335443) (lf 119855827861556) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 126450682740788) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 104464342564896) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 126453166161984) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 1053965465221333044) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1103490773510832196) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 130853695766576) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238822162438) (lf 85766202359836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 954873085387358340) (lf 1053967664244621366) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 4228112407) (lf 5100699688) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920055308) (lf 1144039658134208576) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941733) (lf 9932832788) (lf 1941733) (lf 1941733)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 131950724382772) (lf 11074084997) (lf 11074084997)) (node (lf 15906201741) (lf 139646432968756) (lf 15906201741) (lf 15906201741)) (node (lf 48934106587159) (lf 8486511197877514797142) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 108862657576996) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 119852807847947) (lf 5435957261) (lf 5435957261)) (node (lf 434205) (lf 1117024657037197364) (lf 434205) (lf 434205)) (node (lf 53332690001999) (lf 8191029983444245594120) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 114361558040656) (lf 3162391) (lf 3162391))) (node (node (lf 828750302433935496) (lf 981870486713974812) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127008023044291) (lf 1053952271081603136) (lf 127008023044291) (lf 127008023044291)) (node (lf 55531981545509) (lf 936849886958714892) (lf 55531981545509) (lf 55531981545509)) (lf 3342673)) (node (node (lf 10625612834976808796176) (lf 136347495350312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14966972619) (lf 1053952271081635912) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 101165136805910) (lf 132507192090799) (lf 132507192090799)) (lf 3383707))) (node (node (node (lf 1368199) (lf 119856096297014) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 125351037075508) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951430) (lf 9150639022727563657306) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16376496348) (lf 7674737338654227218470) (lf 16376496348) (lf 16376496348))) (node (node (lf 14027202705) (lf 1053959967663112203) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 963880277192015926) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 101164197281800) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309861) (lf 891820484265033796) (lf 3309861) (lf 3309861))) (node (node (lf 10671579283) (lf 7822320292945868685340) (lf 10671579283) (lf 10671579283)) (node (lf 48933703852041) (lf 1008922871206674496) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012121219142) (lf 6051207677487115059220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)) (node (node (lf 3422871587) (lf 116553870311464) (lf 3422871587) (lf 3422871587)) (node (lf 101553901350691461298487312) (lf 8412724213885960978504) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372026984762097385646) (lf 6272613645666841002010) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 963856091224653852)))) (node (node (node (node (lf 1106053) (lf 4295393291) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 1144042956669141032) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839151123) (lf 1117019159478976588) (lf 5839151123) (lf 5839151123)) (node (lf 1666396739890462770) (lf 114359544709146) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 117653516058635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275027600) (lf 1080981565829988404) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232909905995) (lf 9372063008604333998182) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 101166881636400) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645553156114) (lf 1117019160485757030) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 55531042086981) (lf 1008923970718318646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 7231790286609372577804) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 13556711498) (lf 3506485) (lf 3506485))) (node (node (lf 990879889489084564) (lf 8634058096983858167836) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 981897982089117834) (lf 1117012562409111616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411962059) (lf 7453367392674450538516) (lf 131407411962059) (lf 131407411962059)) (lf 3359083))) (node (node (node (lf 1089541) (lf 123154631229492) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 139646432886836) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 9150593983432754987092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523817079) (lf 8191291205416773091360) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 128652189450304) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 1035953265466703924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 134703462678598) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 936856486981271620) (lf 3293453) (lf 3293453))) (node (node (lf 118208171532435) (lf 963856087936040988) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276696404100) (lf 1117019159478976566) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7181492323) (lf 6051252709085342334988) (lf 7181492323) (lf 7181492323)) (lf 3408201)) (node (node (lf 12819112095) (lf 123151745187880) (lf 12819112095) (lf 12819112095)) (node (lf 6376005711) (lf 1144040757645852736) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 8191075027137100775446) (lf 62129856929871) (lf 62129856929871)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 136348770959412) (lf 13221601413) (lf 13221601413)) (node (lf 129754184630436) (lf 981894675969933364) (lf 129754184630436) (lf 129754184630436)) (node (lf 52232641470487) (lf 9150611998930776129622) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371723990) (lf 122056797306916) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3288604689) (lf 131948912148491) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956063) (lf 5100798006) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 7674566185375712411656) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 1507416) (lf 3293463) (lf 3293463))) (node (node (lf 101165808402568) (lf 900805692213428252) (lf 101165808402568) (lf 101165808402568)) (node (lf 8486466157489772093574) (lf 116553870311488) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603336999258325028) (lf 7453340366678639755276) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473749)) (node (node (lf 10625756967207516209168) (lf 117653516058664) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 8191210135125922136086) (lf 140203907735727) (lf 140203907735727)) (lf 3506559))) (node (node (node (lf 9740205138888510980100) (lf 136348502523958) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 136347495530548) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 9150612004428334268512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640382) (lf 936839987864404006) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 1008926169741606923) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 1053952271081603126) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 7674728314962298044424) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 111063828348996) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 963856087936237596) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 1080980466318344256) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941383) (lf 7305604288900155785236) (lf 135805726941383) (lf 135805726941383)) (lf 3375457)) (node (node (lf 11476967587) (lf 963886874261880872) (lf 11476967587) (lf 11476967587)) (node (lf 132506252353737) (lf 8855464086054305038408) (lf 132506252353737) (lf 132506252353737)) (node (lf 202317723713616) (lf 720660608680460314) (lf 202317723713616) (lf 202317723713616)) (lf 1144000076319801372)))) (node (node (node (node (lf 1597573) (lf 5100699655) (lf 1597573) (lf 1597573)) (node (lf 95668720124038) (lf 4295409716) (lf 95668720124038) (lf 95668720124038)) (node (lf 14295916739) (lf 1144050653250650188) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 91270202834976) (lf 2007219) (lf 2007219))) (node (node (lf 10537279629) (lf 119856096297024) (lf 10537279629) (lf 10537279629)) (node (lf 3691405331) (lf 1026940568519524404) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224209946) (lf 1103463281693196296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 882802289893998640) (lf 3514795) (lf 3514795))) (node (node (lf 10537312389) (lf 1144050653854679160) (lf 10537312389) (lf 10537312389)) (node (lf 117111478853827) (lf 1144031961552699446) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025113761) (lf 666609716570521612) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473719) (lf 122059750096976) (lf 3473719) (lf 3473719))) (node (node (lf 1302559) (lf 8486529180390187106332) (lf 1302559) (lf 1302559)) (node (lf 8634058124478159274122) (lf 1053965465221333056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690218) (lf 891794095985967124) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506539))) (node (node (node (lf 4630585349) (lf 126452897726516) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 117653516058676) (lf 15772016811) (lf 15772016811)) (node (lf 121510330671253) (lf 9150639019429028773972) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 122056528871456) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 136347495432203) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 1144039658134208564) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 7231790284410349322248) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 936857586492899398) (lf 3244303) (lf 3244303))) (node (node (lf 12416376981) (lf 1035913683047710748) (lf 12416376981) (lf 12416376981)) (node (lf 98531217785703672605851654) (lf 1144050653250650166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 720652912099065868) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 14966579355) (lf 131948911951912) (lf 14966579355) (lf 14966579355)) (node (lf 6375989319) (lf 1117024657037197376) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 828753600967917590) (lf 62129856897071) (lf 62129856897071)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 9060220982) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1053952271081603124) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 882806693175001126) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 963886877550231636) (lf 10805715085) (lf 10805715085)) (node (lf 17114325151) (lf 123151745286198) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195727) (lf 90169080578056) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 8191246185913173721150) (lf 3244315) (lf 3244315))) (node (node (lf 10404098780955983101962) (lf 981870486714056732) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 48933166964805) (lf 125351037075520) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820260036) (lf 8191264172823892541452) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424599)) (node (node (lf 10805813393) (lf 126450682822696) (lf 10805813393) (lf 10805813393)) (node (lf 53331750395977) (lf 9150539933640156676168) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 936831191771381782) (lf 140203773485263) (lf 140203773485263)) (lf 85770967089180))) (node (node (node (lf 900799099506311300) (lf 109955995140103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 1008922871206674484) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 9372026976508780085344) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388927) (lf 11140792358) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013707411) (lf 1117012563415990362) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 116553870311478) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 891787498916200456) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522857) (lf 13154058308) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 936859236700815496) (lf 1008923970718318656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108012517094375590) (lf 7305631310497920057364) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 12013854883) (lf 1008923970718318632) (lf 12013854883) (lf 12013854883)) (node (lf 1080987069898670280) (lf 9372062992111659581512) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 7674611231267590848538) (lf 132507191877809) (lf 132507191877809)) (lf 9328656424))))) (node (node (node (node (node (lf 548869) (lf 136347495235591) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1117015860944044072) (lf 55528894308389) (lf 55528894308389)) (node (lf 1080987069898621072) (lf 981902372551442508) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507124760752) (lf 999900282681540634) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 614411) (lf 9060319296) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 1117009263874179124) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769429) (lf 8855491123045232099428) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243140798) (lf 108863060230186) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 1053965465221333003) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 136347495530550) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8191291192222633558024) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 114362497499206) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 9371900838335818137628) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979623499) (lf 1117010363385823296) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801067) (lf 7674593213570546450452) (lf 61030076801067) (lf 61030076801067)) (lf 3506533))) (node (node (node (lf 1204363) (lf 116557561364532) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 119852807667764) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 101165807894560) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 125353654517824) (lf 1187979) (lf 1187979)) (node (lf 3557072917) (lf 1144034160575987764) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 1103489670777962516) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 114361021104176) (lf 3227913) (lf 3227913))) (node (node (lf 47832446984211) (lf 963856087935942684) (lf 47832446984211) (lf 47832446984211)) (node (lf 125907571875973) (lf 1035951066443415606) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709957996704) (lf 6272586616372495335436) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342661) (lf 15972810840) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 3624304680) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104516) (lf 1053967664244621376) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1941739) (lf 8191291198819703324692) (lf 1941739) (lf 1941739)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 128652189450292) (lf 4630814725) (lf 4630814725)) (node (lf 11879669925) (lf 128649974513716) (lf 11879669925) (lf 11879669925)) (node (lf 1098999269653250196) (lf 8855419057754612645974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 104464611000356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 11946770586) (lf 1080992560946430004) (lf 11946770586) (lf 11946770586)) (node (lf 1826911) (lf 828744803935240200) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 111063023157322) (lf 3195157) (lf 3195157))) (node (node (lf 12416458901) (lf 85766202376220) (lf 12416458901) (lf 12416458901)) (node (lf 127007486189767) (lf 1008916274136809536) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442787) (lf 7453277316283856453644) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 53330676293663) (lf 117653515976744) (lf 53330676293663) (lf 53330676293663)) (node (lf 14966989007) (lf 1008916274136842312) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090855) (lf 96767089967126) (lf 132507192090855) (lf 132507192090855)) (lf 3219847))) (node (node (node (lf 581639) (lf 116553870131211) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 117653516156980) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 9150593986731289870426) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712106168) (lf 104464745218086) (lf 16712106168) (lf 16712106168))) (node (node (lf 14026940553) (lf 1144030862041055243) (lf 14026940553) (lf 14026940553)) (node (lf 4362477601) (lf 136347495432246) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162911) (lf 891813890416492552) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277089) (lf 130854635290686) (lf 3277089) (lf 3277089))) (node (node (lf 10537361555) (lf 1080949679992602652) (lf 10537361555) (lf 10537361555)) (node (lf 48933703852101) (lf 139646433067072) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 999876089399148556) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 2617548835) (lf 109956263641128) (lf 2617548835) (lf 2617548835)) (node (lf 62128917192777) (lf 9150548940839411433544) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 122055857782806) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 85766202163211)))) (node (node (node (node (lf 548883) (lf 9060139060) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 1144040757645852712) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933443) (lf 1035953265466703948) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 7674755346455666966554) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 116553870213131) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678096) (lf 1026938369496236084) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12691900403601495457864) (lf 9372026978707803340900) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 1144037459110920203) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 1117009263874179126) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 122054918258696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 130855172161606) (lf 3391797) (lf 3391797))) (node (node (lf 121506572230797) (lf 8634040082585348653084) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416439491) (lf 1035947767908483136) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545428901930) (lf 12349243412) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424615))) (node (node (node (lf 1597587) (lf 119852807651339) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 128649974431796) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933972369477) (lf 9150566961834990714964) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007269) (lf 7453367399271520305184) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 128649974513671) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1080987063388209204) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 1103492972534120516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 909831590682116158) (lf 3195149) (lf 3195149))) (node (node (lf 10671546515) (lf 900805692213329948) (lf 10671546515) (lf 10671546515)) (node (lf 1026930679425286276) (lf 1080989262411497526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181475939) (lf 7674539165976971395084) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 6375596055) (lf 116553870114856) (lf 6375596055) (lf 6375596055)) (node (lf 1695823) (lf 1053968763756265536) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 828747003898052630) (lf 1957999) (lf 1957999)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 136347495333895) (lf 13221568645) (lf 13221568645)) (node (lf 11879620749) (lf 109956263641140) (lf 11879620749) (lf 11879620749)) (node (lf 52232775721031) (lf 8855446079352376918102) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 936838888352776228) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731785) (lf 123151745384459) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 1144046255204073524) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 82472499068936) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 999913478834339920) (lf 3211543) (lf 3211543))) (node (node (lf 87970997764232) (lf 1026906483658768412) (lf 87970997764232) (lf 87970997764232)) (node (lf 7896134315035445444742) (lf 1080973869248479296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 195719848542276) (lf 101164465717260) (lf 195719848542276) (lf 195719848542276)) (lf 3375445)) (node (node (lf 10625756950164884652048) (lf 109955995140136) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16040714443) (lf 1117002666804346952) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 12349259798) (lf 140203907735783) (lf 140203907735783)) (lf 3408255))) (node (node (node (lf 1630343) (lf 123151745204235) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 126450682921012) (lf 11879702699) (lf 11879702699)) (node (lf 999917328870719638) (lf 9150666044325327929434) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 891803991590617126) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252833928) (lf 1117010364392734806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 5033730115) (lf 981894675969933366) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 12349145096) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407))) (node (node (lf 14698143899) (lf 8412616103305648078876) (lf 14698143899) (lf 14698143899)) (node (lf 12101460473106039095364) (lf 1026937269984591936) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13208400242012121219110) (lf 8191029990041315360788) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 6644097059) (lf 123151745384488) (lf 6644097059) (lf 6644097059)) (node (lf 101553901350691461298454544) (lf 8486511190180933402696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372022478413690945710) (lf 7231844337501482516506) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1008892087498440732)))) (node (node (node (node (lf 1138821) (lf 9328656436) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1117024657037197352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107586579) (lf 1144040757645852748) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 999883785980543002) (lf 2023669) (lf 2023669))) (node (node (lf 9887797105876965343236) (lf 117657073008704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1117010363385823284) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 12349472816) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 1144040758250029158) (lf 10537312403) (lf 10537312403)) (node (lf 55530505150469) (lf 1035945568885194806) (lf 55530505150469) (lf 55530505150469)) (node (lf 1585320401054597152) (lf 7305577262904345001996) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359031) (lf 122059347443786) (lf 3359031) (lf 3359031))) (node (node (lf 990879889489084556) (lf 9150566931048665137180) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1053955576127045770) (lf 1144034160575987776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411962027) (lf 7674728321559367811092) (lf 131407411962027) (lf 131407411962027)) (lf 3391851))) (node (node (node (lf 872488965) (lf 125353386082356) (lf 872488965) (lf 872488965)) (node (lf 1342097980609806346) (lf 109955995140148) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1531272257522515988) (lf 9371954912317672259668) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147495) (lf 114359947362336) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 131950455947328) (lf 1302663) (lf 1302663)) (node (lf 2031801) (lf 1053967664244621364) (lf 2031801) (lf 2031801)) (node (lf 999919527894007962) (lf 16443293766) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 107764488273988) (lf 3326221) (lf 3326221))) (node (node (lf 963857191810515078) (lf 981870486713958428) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1630279) (lf 1117021358502264886) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 7231844329804901122060) (lf 15504023779) (lf 15504023779)) (lf 3457353)) (node (node (lf 14966595743) (lf 125351036878888) (lf 14966595743) (lf 14966595743)) (node (lf 7449747535) (lf 1080992560946430016) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 87970996813846) (lf 62129856929839) (lf 62129856929839)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 139647037456436) (lf 11074183301) (lf 11074183301)) (node (lf 129754184630412) (lf 1008916274136809524) (lf 129754184630412) (lf 129754184630412)) (node (lf 47834326425623) (lf 9150621006130030886998) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 130852890460196) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 136348502523980) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672815) (lf 116553870213174) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 720650713075810312) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 14899675230) (lf 3326231) (lf 3326231))) (node (node (lf 101165808386184) (lf 85767007764508) (lf 101165808386184) (lf 101165808386184)) (node (lf 8486466157489704943750) (lf 117653516156992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848296484) (lf 7453367388276404027404) (lf 195719848296484) (lf 195719848296484)) (lf 3490133)) (node (node (lf 10805829789) (lf 119852807749672) (lf 10805829789) (lf 10805829789)) (node (lf 1712209) (lf 8412670170690432434248) (lf 1712209) (lf 1712209)) (node (lf 140203773485287) (lf 104463671476246) (lf 140203773485287) (lf 140203773485287)) (lf 9060220939))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959414) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 139646433067060) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 9150621011627589025888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 8191291208715307974694) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 1026940568519524363) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 1080973869248479286) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 882780299661443080) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 936856480538820676) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 1026906483658948636) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912455598217) (lf 1117009263874179136) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846534) (lf 693635712381304852) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408225)) (node (node (lf 12013838499) (lf 1008922871206674472) (lf 12013838499) (lf 12013838499)) (node (lf 123709085524113) (lf 9150611991234194735176) (lf 123709085524113) (lf 123709085524113)) (node (lf 202317723713584) (lf 8191075029336124031002) (lf 202317723713584) (lf 202317723713584)) (lf 9060122664)))) (node (node (node (node (lf 1138823) (lf 5100699659) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 109955995058228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 8043744303011894837332) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7674638256163890004000) (lf 2023651) (lf 2023651))) (node (node (lf 10537246853) (lf 123154362794048) (lf 10537246853) (lf 10537246853)) (node (lf 1466531) (lf 1035947767908483124) (lf 1466531) (lf 1466531)) (node (lf 1558295504352788506) (lf 134702523547656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 891809489148756016) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 85765396955164) (lf 14295474325) (lf 14295474325)) (node (lf 125907571876035) (lf 1026940568519524406) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 81373255860236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 8781650092559614853200) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 8634112140179386712092) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 1080987063388209216) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 8191246162823429537812) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 126450682724363) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 119852807749684) (lf 1400995) (lf 1400995)) (node (lf 1098999269653364932) (lf 9150666041026793046100) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800663) (lf 130852622024736) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 136348770959424) (lf 1695903) (lf 1695903)) (node (lf 12013887643) (lf 1053968763756265524) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 7305577260705321746440) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 108863999901766) (lf 3260687) (lf 3260687))) (node (node (lf 10805764233) (lf 1053928081825628188) (lf 10805764233) (lf 10805764233)) (node (lf 98531217821735768226848774) (lf 109956263641152) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772475619) (lf 87970325725196) (lf 15772475619) (lf 15772475619)) (lf 3391821)) (node (node (lf 12819095703) (lf 136347495333928) (lf 12819095703) (lf 12819095703)) (node (lf 7449731143) (lf 1144046255204073536) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 7305658333195195957270) (lf 69826438324327) (lf 69826438324327)) (lf 3449251))) (node (node (node (lf 1105927) (lf 4295409675) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 1080973869248479284) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 9372026971011221946454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25233924184) (lf 891813892429758502) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 139650795946142) (lf 125351036977206) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202833862875) (lf 7231871349203642138632) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 108864402407486) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 1008892084880932892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 126450682921024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820260004) (lf 111060070252556) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490135)) (node (node (lf 15100813469) (lf 128649974513704) (lf 15100813469) (lf 15100813469)) (node (lf 62127843418185) (lf 9371900862525073948744) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 8191291199919214952470) (lf 140203773485231) (lf 140203773485231)) (lf 85765396856843))) (node (node (node (lf 1138699) (lf 109960223064128) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 1026937269984591924) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 9372063005305799114848) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310257855) (lf 122056931524646) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 117653516156982) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194654) (lf 8191246156226359771144) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195179) (lf 122058944790596) (lf 3195179) (lf 3195179))) (node (node (lf 1946378261) (lf 8486457122796149047324) (lf 1946378261) (lf 1946378261)) (node (lf 110514207752328) (lf 1026938369496236096) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108016365720617126) (lf 7674566191972782178324) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461)) (node (node (lf 15235080355) (lf 1053959967663112232) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322158224) (lf 981901273039798348) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507057660081) (lf 8191120065332397817882) (lf 132507057660081) (lf 132507057660081)) (lf 5100601355))))) (node (node (node (node (node (lf 155659) (lf 136348502523944) (lf 155659) (lf 155659)) (node (lf 10773132748219717271556) (lf 1117018059967332392) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728595) (lf 1117010363385823308) (lf 1728595) (lf 1728595)) (node (lf 132506990543024) (lf 12349292570) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1155211) (lf 5100797963) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 1144030862041055284) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 9150639028225121796196) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203706269886) (lf 8191291210914331230250) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7748434236364146507923) (lf 1080987063388209163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530236715075) (lf 981901273039798326) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018385) (lf 114358336749576) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 999907975236354118) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682651) (lf 8043744272225569259548) (lf 121506840682651) (lf 121506840682651)) (node (lf 99739700883462732043010058) (lf 1144031961552699456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 93468420816916) (lf 61030076604459) (lf 61030076604459)) (lf 3539301))) (node (node (node (lf 1335435) (lf 117656804573236) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 123151745204276) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 999900283084193824) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 126452897726528) (lf 1187975) (lf 1187975)) (node (lf 1387137825643986964) (lf 1026943867054456884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510733373595) (lf 1103490772168654896) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 999895880608448560) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 1116978477548240924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 1053965465221333046) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709823778976) (lf 7231817308207136849932) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162439) (lf 130856782774366) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 4295393320) (lf 4228112411) (lf 4228112411)) (node (lf 1495239061920104460) (lf 1080989262411497536) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177957) (lf 114359142055956) (lf 16175177957) (lf 16175177957)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 131950455947316) (lf 9463472261) (lf 9463472261)) (node (lf 11879669901) (lf 131948912050228) (lf 11879669901) (lf 11879669901)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 107763145932836) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 1144024265575612488) (lf 2214731789) (lf 2214731789)) (node (lf 532533) (lf 1117021358502264884) (lf 532533) (lf 532533)) (node (lf 53332690034775) (lf 7305586267904576503816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 999910180299456586) (lf 3227925) (lf 3227925))) (node (node (lf 12416360585) (lf 85767007682588) (lf 12416360585) (lf 12416360585)) (node (lf 127008023060679) (lf 1026930672914726976) (lf 127008023060679) (lf 127008023060679)) (node (lf 8634112179769926238370) (lf 882806691430170636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601)) (node (node (lf 53330676293661) (lf 123151745204264) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040730831) (lf 1026930672914759752) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735787) (lf 891813891356016662) (lf 140203907735787) (lf 140203907735787)) (lf 3416479))) (node (node (node (lf 1122439) (lf 117656804573238) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 119852807847988) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 9150621008329054142554) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007277) (lf 7674728331454972461094) (lf 2007277) (lf 2007277))) (node (node (lf 11879587985) (lf 981902375571374166) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047604256) (lf 139646432968758) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 909828288926007304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359011) (lf 7453376426261984362564) (lf 3359011) (lf 3359011))) (node (node (lf 120407060603027) (lf 1116978477548437532) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120437257) (lf 963886874261880896) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365639) (lf 9395961868) (lf 61029808365639) (lf 61029808365639)) (lf 3440987)) (node (node (lf 2885984291) (lf 954873077803057192) (lf 2885984291) (lf 2885984291)) (node (lf 101553310987325458780586000) (lf 8634058121173113978952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8855513644349823500462) (lf 130851950936086) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 85767007469579)))) (node (node (node (node (lf 548899) (lf 4295393287) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1080992560946429992) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 1117018059967332428) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 936833390794637338) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 116557561364544) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1035945568885194804) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987498056) (lf 9150639029324633423974) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195139) (lf 909828291610361904) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 1117018060974129252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55530505183301) (lf 1144030862041055286) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 130851011411976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 114362765934666) (lf 3424565) (lf 3424565))) (node (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314800843) (lf 1053962166686400576) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 104463537258516) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457383))) (node (node (node (lf 1597603) (lf 123154362794036) (lf 1597603) (lf 1597603)) (node (lf 1333088032240467976) (lf 131948911968308) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 46734814781461) (lf 8412724220483030745172) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 108862389141536) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 128651921014848) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 1117015860944044084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 134703328460868) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 12752191550) (lf 3244301) (lf 3244301))) (node (node (lf 14429642899) (lf 85767007666204) (lf 14429642899) (lf 14429642899)) (node (lf 8412670170696942895236) (lf 1117018059967332406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806339) (lf 693631314334793740) (lf 6778806339) (lf 6778806339)) (lf 3293511)) (node (node (lf 6375858207) (lf 117653515960360) (lf 6375858207) (lf 6375858207)) (node (lf 5436465227) (lf 1080990361923141696) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 7674566193072293806102) (lf 62129856929895) (lf 62129856929895)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 136348502523956) (lf 10000375941) (lf 10000375941)) (node (lf 15906152589) (lf 954873077803057204) (lf 15906152589) (lf 15906152589)) (node (lf 52232775720983) (lf 9150593984532266614870) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 999889283538681892) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473609) (lf 125351037075467) (lf 3288473609) (lf 3288473609)) (node (lf 35738356211759) (lf 1144050653250650164) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001951) (lf 693629115311538184) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 13960151120) (lf 3227927) (lf 3227927))) (node (node (lf 101165808402580) (lf 1053928081825644572) (lf 101165808402580) (lf 101165808402580)) (node (lf 8486430125394151096454) (lf 1117002666804314176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 195719848542244) (lf 999900281742016524) (lf 195719848542244) (lf 195719848542244)) (lf 3391829)) (node (node (lf 10625756967207516225564) (lf 5100797992) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14966972615) (lf 1144024264971223112) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 7305766419586253045782) (lf 132507192058063) (lf 132507192058063)) (lf 3441023))) (node (node (node (lf 1122313) (lf 128649974431755) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 128649974612020) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 9372026973210245202010) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826438225983) (lf 108862791794726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 1144031962157006934) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 1008916274136809526) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 104462731952136) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 7674755369545411149892) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 9150485866255372320796) (lf 14698111123) (lf 14698111123)) (node (lf 114912455614661) (lf 1035944469373550656) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400238163494748198) (lf 6051225691885624573972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3318163)) (node (node (lf 87650737709102135901454371) (lf 131948912148520) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 123709085573321) (lf 9150593976835685220424) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 7305631313796454940698) (lf 1974385) (lf 1974385)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204357) (lf 109960223064116) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1144046255204073512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430150867) (lf 1117021358502264908) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 90170691190816) (lf 2007267) (lf 2007267))) (node (node (lf 9887797112474035109892) (lf 119855827861568) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 1144031961552699444) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 9372063010803357253738) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 104465416306736) (lf 3449251) (lf 3449251))) (node (node (lf 14295408787) (lf 1117021359777448042) (lf 14295408787) (lf 14295408787)) (node (lf 55531042021381) (lf 1053959967663112246) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212113) (lf 7453151215494289850380) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408183) (lf 130855440597066) (lf 3408183) (lf 3408183))) (node (node (lf 990878240020267148) (lf 8634085118581622439964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398212746) (lf 1026943867054456896) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407411765419) (lf 882786896731209748) (lf 131407411765419) (lf 131407411765419)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 125351036878859) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 5100798004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147479) (lf 999887084515426336) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 131948912050187) (lf 1433735) (lf 1433735)) (node (lf 12819259563) (lf 1080989262411497524) (lf 12819259563) (lf 12819259563)) (node (lf 15101305051) (lf 630578720528236552) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 999906881764573252) (lf 3162383) (lf 3162383))) (node (node (lf 10805764245) (lf 1008892084880834588) (lf 10805764245) (lf 10805764245)) (node (lf 56630687899719) (lf 1144042956669141046) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 7305631306099873546252) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 10671579287) (lf 126450682724392) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 1117021358502264896) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 8191093041535610290198) (lf 69826572574823) (lf 69826572574823)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 139646432870411) (lf 13221666949) (lf 13221666949)) (node (lf 129753781928076) (lf 1026930672914726964) (lf 129753781928076) (lf 129753781928076)) (node (lf 52232641372183) (lf 9371981935014948159574) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 7305703377987562766374) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436219409) (lf 136348770959436) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672799) (lf 117653516058678) (lf 69823216672799) (lf 69823216672799)) (node (lf 105784551419033653416149022) (lf 87970057289736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 15973417070) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 954848888547180572) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 119852807848000) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 108861046964236) (lf 125909316706469) (lf 125909316706469)) (lf 3359063)) (node (node (lf 123705863954589) (lf 123151745286184) (lf 123705863954589) (lf 123705863954589)) (node (lf 62127843434573) (lf 8486457146985404858440) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407411994831) (lf 108861718052886) (lf 131407411994831) (lf 131407411994831)) (lf 136348502523915))) (node (node (node (lf 13490004101) (lf 139647037456438) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 963886874261880884) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 9371981940512506298464) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 114360350015526) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10134659219) (lf 1053962166686400523) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 1117002666804314166) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579551) (lf 107761266884616) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408169) (lf 114362363281476) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 1035913683047907356) (lf 18143888236557) (lf 18143888236557)) (node (lf 114362699792580) (lf 1144030862041055296) (lf 114362699792580) (lf 114362699792580)) (node (lf 1108016365720846502) (lf 6051252713483388846100) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440993)) (node (node (lf 15235063971) (lf 1117009263874179112) (lf 15235063971) (lf 15235063971)) (node (lf 132505178546321) (lf 9150639012831959007304) (lf 132505178546321) (lf 132505178546321)) (node (lf 202317723467824) (lf 7674593216869081333786) (lf 202317723467824) (lf 202317723467824)) (lf 4295294983)))) (node (node (node (node (lf 1204359) (lf 116553870114823) (lf 1204359) (lf 1204359)) (node (lf 126455045701766) (lf 5100716084) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 96767761055776) (lf 2023635) (lf 2023635))) (node (node (lf 702640716170477700) (lf 123151745286155) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466515) (lf 1053962166686400564) (lf 1466515) (lf 1466515)) (node (lf 12765570287405265141786) (lf 1103489669972656136) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 108863462883376) (lf 3383707) (lf 3383707))) (node (node (lf 14295408773) (lf 85766202261532) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 1035947767908483126) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958095056) (lf 5682272791614206427148) (lf 123709958095056) (lf 123709958095056)) (node (lf 3350935) (lf 130855843250256) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 9371981903129110954012) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 1117015860944044096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 108861583835156) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3375473))) (node (node (node (lf 2483134469) (lf 128649974415367) (lf 2483134469) (lf 2483134469)) (node (lf 15771984035) (lf 123151745286196) (lf 15771984035) (lf 15771984035)) (node (lf 1098999269653364884) (lf 9372062998708729348180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800631) (lf 91270471270436) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 139647037456448) (lf 1695919) (lf 1695919)) (node (lf 12752142506) (lf 1080990361923141684) (lf 12752142506) (lf 12752142506)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 999907981276201030) (lf 3293455) (lf 3293455))) (node (node (lf 12416458903) (lf 1080949679992504348) (lf 12416458903) (lf 12416458903)) (node (lf 98531217821735768159698950) (lf 954873077803057216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 90169349013516) (lf 15504007363) (lf 15504007363)) (lf 3440973)) (node (node (lf 14966579351) (lf 139646432870440) (lf 14966579351) (lf 14966579351)) (node (lf 7449862223) (lf 1144050653250650176) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 7674593214670058078230) (lf 69826438324303) (lf 69826438324303)) (lf 3473785))) (node (node (node (lf 73735) (lf 9328656438) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 1117002666804314164) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038389123694614) (lf 9372062999808240975958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712122612) (lf 936849888703545382) (lf 16712122612) (lf 16712122612))) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 4362592305) (lf 126450682822710) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195679) (lf 91268592222216) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 114361960628286) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 1026906483658850332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 48933703852103) (lf 128649974612032) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099004218327990436) (lf 8781559983183671934988) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178841)) (node (node (lf 123705863938193) (lf 131948912050216) (lf 123705863938193) (lf 123705863938193)) (node (lf 62128917192781) (lf 8043744296414825070664) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 114359276273686) (lf 140203773452495) (lf 140203773452495)) (lf 85771235524636))) (node (node (node (lf 106507) (lf 109955995140107) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1035944469373550644) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 8634112179761805312100) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773386943) (lf 130853024677926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 119852807847990) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 108860778528776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 130855037943876) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 8634031075386093895708) (lf 18143888187405) (lf 18143888187405)) (node (lf 114362699792520) (lf 1035945568885194816) (lf 114362699792520) (lf 114362699792520)) (node (lf 9076870067985174806694) (lf 720657310145576980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 15235113123) (lf 1117010363385823272) (lf 15235113123) (lf 15235113123)) (node (lf 1080978823360086160) (lf 1035944469373550668) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507124990160) (lf 882806692369694746) (lf 132507124990160) (lf 132507124990160)) (lf 117656804573224))))))
set_option maxRecDepth 524288 in
private def p31243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d563bd87548e871dec3a1478f8f4e1e623c4c7a70f1d1d063d387408e6b1e9c39a47838f4e1e0a349c7cb0d2507be3e581ee8ee31f2c3c9476f8f961e2238fc71f0ee11d8638f87608e971c7c3a547258e3e1c92375c76f0dd51db63ce876c8dcb1e7437246e98f8a1ba2309c7b30c251b9e3d886128d271eac30941ef8dce07ba008c69300211a4634880108d171a2c0084fd181ea01847e85017833a405a10dc06b0435198e3158662872702341c9455d8c5a15721cac08d07290e660468398843f01ac10f421d80d60872110c06b044110fe317843e869f01b41a7413580d204d204fc087013d156e316855a8ac718b42b1455f8c5a157a2b0c62d0ac111163178444888318bc220443d8c5e10f2221c62f088501ee033807a8cc318ac3304f3781123cda0b8c08902e10d46036835086a701b41a9434d80da0d3280dc6490cbd3d9617c8f649eaf012c7ab422380d6088a80cc6e30395405e04080f302ea056a80ac54300613f6e0678fda9fe3069c03182ad1fe10d560368354a02713fc2809011883e12ca807c5a504a91c062e386868dbb1c0436e46d78d561f0c36b500d81e2049a805c0f9006140261028f40a00f197c15a5005868e11c2801c2790bd91af6033804b00f5028e35e80a2a00303ac7ffc3c501811b263ce86c89ffb0fcc3034fdd8e4e1a8250bc7290e731f1439c4397811a0e5a507c29101811afe05186bf02510e6e046839a9417282c50785bd142d0a2e10382c705153f1e1e285028f5b02b414947458f5a0e6a1f4c74507d11eb601180c08d831b0405147498d4a1d2235bc6b701451bd63e387ad0c251b4e02f8227007201c2005c0cd0452097402f86d30ede1bd410a800b00063f1a369c05f0d4e1b4c7ee4fcd8d9e1b6a347c01101463f343474ffb84e617b27fcc1f304a91cc638f87308d731ae40514f5581460fb47aa86b69fef09cc2ff4ff580be031404880731fe71a943574ff181ea049a7f7c411098e12627ddc06b1f753fb62058432846b020c11a4feb8df21efa380c79d0e011c0e3a5871f0d691ace381876f0d65086e137821a8df31e9c37c469b8d361d527ddc26f1f753fa620285109fcf18cc32c4fe58f9a1d963e387649fc71444202865a8f771ef43dd474f8f8e1d3a7f0c63d099a19d23e4c7cb0f923eaa7efc3c701811bc63da86f08d4b1ed43524fdb80c608a401b80708d5b1f143564fc39e721df2397c54f0dfb184c7e1877c8ddb1f1437e4695808e01240cb468d8dda1bd434686950d421cbc7ed46bb8d76028a7edcfdb00e91cae3da872a9fbb01c40008126851b0a340514709811a0f0406046cf8f6a1b3a35fc6cf0f6a1aea146c6bf051a1a543844fdb800a0cea365c7c30d953efe03880a31f7e1a827ecc27b1faf01ac10d4fd58f3a1b727e9c36f06593f167e286ec9fa306940934fcf8f861bb236cc7c50db11c9e3e187269f9b1f1435c4fcb81a63f260e586f381463efc36f46d18da21e743794fc7824e01c43658fc58f861a82362c7c50d893f0e3e587aa9f831f343cac7c70f291c1614580a30e0a3efe3e186b69f7b01ac13d8fbb83e2086a7dcc06b04f607c410e47a58fa217d434cc6990f493ede319869f0ce53d2e0268f4a9e7b18cc79e4fb58b9a1a0a38ec48907ca3e0a34ec69d0e393ece0fd81fd0c5137061088dc09f6310d47d7c7550cb61a6e34d87c08d3f1a7c3e44fad8c6a195a7d5c6330ce91c363e3870c8d3f1a7c3db865a9f5303a40f14fa78c820cdc22c4fa58c66196a7d1c2870be93e867b380309f3f18fc33a47158f961c527cec50f1f371d3c3e387749f3304740c94f978c5e105c260811d087d3e561ea85fe9f27102c21a4f918c96197a7c7c29704220aba3d7c7af0c251d463de87509f1b191c34147638f961d8a32fc62b0cbd1a5e34b871905613e2e30987670f7a1eba7c4c4590e9a1d5e3e587568e1f1ef43874f87805600b42a34f858ce217cc3e487cb0f3d3e0e32b8f818a1e10163dd87bd0eed0fee1fd80ad08093dfe316855b0cd210f27bec63f05a20aba7bdc4791ef310242194f77802e00b41954f7583ea07cc162447385f211ca7b9c08d07920be41cd4f7186be33fa7b7c06d069e19441a64f6d8e5a3dae3ce86d09ed302cc05c80309ecf07d40fb86289ecb01b41e4834c9ec701b432f86490c960d527b0c5ff0c0e09cc6d4c3d30181367630e862308dd35b66d48d6d08a23672331c6490cc50fae1d783ea9ebf13242894f5d814e02d40f146658c5619927adc2931eb302ec0f14f5780ce038c03d4f558f861d127a9c2730bd511ce04683c9072511b6239861f08d93d4628e866a9e9f145c3354f4d88de11b432884fc9e8b02341798f4489fb0f0c036836f05e20d3a27cc4fd017a13e27a5c06701ca0dd403d4f49836a146c1e284fe9e8f019c1e18373069d3d161e083929e870e142c64f418cb2153c79fc7b90eff1f1c3bf43f5870a12721f7c3ef07ea030279ec6590ce63cee3db8f398f961f2279bc10502e130c6311861f0af615d413e821a984b3094618847b1899309623f848518493cd631c865a9e67106c20e8030844707e413a82229e63131c20884969e5311f41ed8f2896272c4c23f848116892c4e5a0848916f52bae7988aeb09122c4a798c47f09022bba797cb85173e11f45a74f2d842208b2795c3dd07ca302a794c33706d9) (ReplayFast.packedGroup 6 0x461e79c8672a09b168482651858626460e30991818eaa10ca8bfc3851e6145f62d68672a2db12dc8b6509da13a14428bdc087002a022c013820d04ad45e6043808b04aa09442d5915ca2ef1e0c38851758cd209528b9c0870112130408e8196a00b19448025171897a42da688cd7702ee34428b7c52d0a9d45b6046808909ba12c28b5c3850b1145a61c28496a2cf023404484b922c545961c2858ea2c7106425951618cd206528afc5a904a9457600a915b804e08328acc08d0112107c27684b4a09b0234045904c8d2f1a5c3e7515789c614828aac4c90931454e043808922a312fc8a7c1dd032945363c087cea297192c3304d3b82f634ea8a4c26f03e208728a3c501015210021c5c3b705de0cfc50b838aa28b03ac200514381ea1afa8a0c08507721ada89fc5090a1a3412103c22703ca081a89ec63b0ce544ee0d980c0a273039c0da80c0a26f0f441a951359aa200f46c647c98f921eda899ce7b0ad23c22898c40b093144be2aa912d9e7e196288fc069223d427e20f909ea25714b42a95129a232030404482c49a270e7c1ce8d12a24f17d4892c6990f7d448e2958533165544867f284988d531d84354511f80da11b288ec1a501ea056a88dc51b07f93fd60218ff4a233022c13b80c08d7f018435f5117834a056c7e68128a22b01640185113836e03fc09a5111879e0d4a874c3c921d1443e2c582cd04660afa886c76b0fa61da43c785b10b121824338510b9e7219c2884c52b0a9d441e2048477086944163b7877ca1ff102487f51038efe153a397c52b0e5d44063bc87d2a1ff11dc7f0843521fb1d443e750fb897e148287cc4bd0cd543de25e843ca1eb107c25750f38b6219ca878c27705b943be20c843ca1db168433550eb81be1002874c2f9069d439e30f865ea1cb16ac33550e38a9a438639e8796a1bf169c30350ad8b4a19aa199d0ad07510ca6194801b06654376179832aa1b7197c30e855ca1b31d041d450d78992144286ac4b9083210fa869c7b91f4943463a7877f0a9a183421950cf86260ea2866c4090e9e10ca865c41908854326316866aa18f05a40cb50c5a15a1632861c3212183105c22050bf8642111285ec3f30a4d42ee2628670a1731d4421942f58c4615742ad805905ea0caa85bc417087d42d612082c48b1b16c42c650b38a6e1662858c61b0cd542be16682c0a15b1dc439d50ab8e9e1334854c7750a1d3dfe1908f7ea14f132424d50a58f82196a851c7b90cb5428625d909f82d212ba84ec7750eee1d3c3dd84350c16196a84dc53b0a7200c284cc4190959283e1478a0ea12f185433550958ba603020efc1df03ae0302849c11d087d41de83b8522a12309042cd48a984820afa41ec83d058e22a2847c7410ed14236042807f2109422e042808320f942262c78657210f1eec3cb508587be0e9a841c67d058142067f7907f8ece1eec32d507d8a5a163a83dc40b093941e63278688a0ef021c06d80c0a0eb014c04f504580aa08327eec0e920891ca6356872880eb0cec7ee8074a0e706d40748ffe9d3b05fc0484e9b8a7a166274cce9b1d3a0da474c4e9b86ba0d8c74d5071808e027a837c2730bf60f1c2f3506d883e12b2835c64f0d0540d60489035039941a60d582ad024d419e20f84b709b212b2832c2f108ce40ba819c5a320651f0e35686ed0f8540562a290148a8f151c31450638c5e19aa830c087032d417e260866a85fb138c28f42fb85fa0bec314505d85ee0caa82dc3c3069d416620b843ca0af1e043b384969b9304f46e44fc58ba21a02369c40b092d08560f286d31f8a085282ac069037a0302829c64f09c61a127f9c03506ce0e8c0398ff30125414629b855aa09f1684826c5c70b39412e2fe866aa093099c35d504781ce0ff41ff85fd1ea1411628d81e2a0871b6437081caa08316a412b503f84e207048004da9838236a281ec5eb0bd240ee29e859ea0730bac19c50378b92030281ac6ad0dc136a613f8da8a06714dc2cf50318b42167a817c3cf06991ace01a80c50d6540b61d18092a0570f0c1a650298a1a0732368cf67041908663688218a04f3dac008502587860ff2811c5590cd54086178832aa03f00bc196501d8c5619aa1f4c6b707d1403613f85ea9feb10c408846c98d92004236ec2f106a908de0ad86dd046d3dc6127866a9ec70f44178834e9eb70bac19d4f2f87860d523e5c64f0d011f1e2d282528f8b19fc13f82dc8f87024400182368d4b024435286ae8d670244359823685ef0bdc17a86288f7b193c27186808d4b1a9403847b58ef2143a3d9c0e907f91ec6205830d08651a36032868c8f5f01fc7fa47ab8c563d8a3d3c0e71eb51e765898f2e8f33067c806400b833e002a3c9c36b1ee101d602f807480e3017c038407380be01ca0adc08102b508560318214812b01fc04a409780fe025a0aec08102b9057e040815e8677019419d409180fe02421c4c08507110ce60328338867f019419f433d80ca0cf210cc0630431085e031821682530184094412b80c204aa093c061024d0e1e0428386812701fc049478d87be0e9211bc083046d0e2e042838a8f031ef43d7477b8f7a1e323adc7bd0eb51c663de87188e7b1ef43c047378f8e1cf2348c7b50d211b1e3da86c68d6f1f0c35b468b8f861a2a391c7c30e6d1bee39186fa8ef31dec3bc476b8ef61daa3aec77b0eb9)) (q (ReplayFast.packedGroup 6 0xcbc201857d06c61b5c262911f0ffe3aa236bc06b1cf515f6036806b1cde01b40348dd7065e100c1ab806d0afa3a6465392388afb100c114800f0dae37bc262911f0afa01b464d8d9a8daf100c036832f001e131488f806b00d21b5c75e8dcb1cc23a4c3ffc45704521ffa36bc06d001e131488f806b00d20d8c6e38e5d0dae15f622787fe8807019c676857d001e131488f8ca5242a0514201806d00d2019c64e4ca5801e15f42628c9b828a14822bec35700da019c64d432f86ae01b4033832f197e15f464dccbd193633041ad9239197515f61978cbf06ae15f41ae8363194a48e46cb4cbf80da32fc6718d9b06d63662671c36306c2368a65fc06d00ce32fc65e4cd18a12334a64eccc719a2113c28488e88807019c22688e90a12335a197c3570172029c036806900ce0cbc6598ebb19ca33ac64e835b2096338c6cf84029d7701b490d4d9fa46e3d440a94cb380da48b4659836306c23b2a659cebd06d63aea197c32f001d32ae03387ed242a0d7c6834c9f85961faa417ceed06d23c22197c35700da20bc1978c9f19aa32cc1b48caa99ab0d741b18efa905f13141ab806d0cd6051429091f1105e484467e8cd50fdb0d8c3f64cd5a4563326262911f00d2019c66a8d031992142c22b88e899fb36ac262911f00da01a40338cd119f644fc663844f11d11fb61b08f18801f0d5c00787ed1b3e33f41b0835d06c648c49178ef90a2e3bd2918cd9f19fa003c3f6835706ba0d8c91d9233246148ee1978caea4670d8c1ae83570cd648dc77d523186c60d849188eca99fb003c3f68d9f06ae01b467e923b06d20dac77492331d7548ee03683571d7a3c0c1b392331dd533f60368f091b3e0da43f68cfd0a2e0d5c0368eed196a48e633592378172029c90883fe842b089c10a4d9f8fda003c1ab806d00ce367c916923719f633e41b2923319e148de916806706ae48dc6818359246633d291bd22d00ce0d5c1af835b246633ca91ac7c91fcd48ce9179231828a149a917c023002610ec195522d80da019c6728ceb06be33a26cfc7ed1b3e48549158357065e029c05c83ff24223d3a915c06d00ce328e9158cfe994316a43354c9f80da019c6518ca106b6327a915c35b19ed48660cf81d0865f008c009862f0c5a0cba6cfc0671a1920be05b80a705251fb63f68d9f1bca242403388dd090e342c6cf8de512122374243882f06ae008c009832b06ba3bea417cd9f1bca24243f688dd090e48623f6cd9f001e04743f682cb105d36ae782836b1e11003e2be800f06c636aa0f6c51b029907ae0f681eb0d2548a632b92138d261eda65fccc106be32fa6cfc5052426367c00752278e5a1cac7b586bb000e04a26cfc5051b3d487e10888069b3f379490f8d9e8df31c4437c822ea44b14d42ae52238c46187423851eda3da337a910c7ef038e22e27e7cfcf042d487e244848311be0474427921d85961fba909d213243a0d5c03691f11e0948761b18d9f86ae02e4053921307fa3c622bec06d1b3d15e62be861d0af1329601180130c5e18b41978ca4a4373b4c1b18ec09bdf0d5c8f84d37a43637bc0bd8d36a43705fc0ba8d28a3bf19448ef52178c6619c2909d21706d6484c90cc06d1e11485e1ed8de5242e122446a5217a426019c0368cfaa42b019c685521380ce0d7c1b08d0aa423008c00985a7065947a632691e8a41f0bbc1c35143834a450a03ac4b90cd5003e0338cc28007003c0018074a41b01a40338ccca417191c33052098386052a903c5a70ab54816295854ca3fb0a5c8fe5203902208144504de59bca47cc32f5201858e2082423c2c7108d47fe163885aa3eb02e405a806d00d214048fa84fea3fb14ac88486430df947e60368069082e11c28f9c0b9016a192c8f94de59e4247e40348de4a3f347e42288cfca3f7191c32f4cfd80da3c2a665c06d00d2019c6848ccb08a233f28fcc06900da11b48fbc891058e209a8fac41f08e147ce3238500a3e302e405383fc9e4f39f478585691e4d227644e82c7105d442e8858772a3df19d43dac7b50fa547b61128ce0a3d712ec0b48192a3d301b403585cd0af9479e3fc87f5858e1fd28f2c4bb0cd50b3e16782aea3c716ac2b151e1914e0b1c41d51df80da01ac746c5350af51b5e036806719ca08a4746468d8d1a085a100c6230c4e08020aec0cb035205ec24a902d0dae05728eec2eb06b60ce28edc4c1087947667b4834ea3af0f441a751d58bae14f42ba51d385e60e4a0aec0f302f605728e8cfb31fad473e1808628a39b029c05282f300ae00c28e5c0d900f547268e08628a38f18e48e2cae323870b1c51751c1879a164c1808394a31345c48ab8137231146c60ef91b09b071e3c2c44d818f1e1da26b5cd811b0611446b551bf8f721dfc2a651bd8b9a46ee32686809e5f0df47978380a373106c19651b78c1e0a9a8dac311236714b42a651b1897e148a8d7c30f0a9946b60d99118a35313248d4860d0c1646ae2c48fc10ce146a6264910d2341469e18890d0a34b14d42ad50dd8aba156c02c90dca34716c4871c52d21c616228d0c4c9092d467e296877d0ee216228cec5af0a6616228cdc31d064a00c281dc08d011640ea8ccc2810be9465e39e87a2a32b08447315193860a11028c8c75708b53ed63268fb4a31f0f742f9518d811a022425d84b0a3170f6c1868eb2a313105c271864f08dd) (ReplayFast.packedGroup 6 0x3cc088482f99aa20ba84fc5b1235141fe0ee90fa840f00e4103502d819640b27f9c0f5222d3a7601e8e9c9fbb032c7f947af806a1eba3fec4bb0ff9206625c881883f707ec10f4ce183763382655c1bb19553f361688f9e8f8b07043e24f4d8976427a7a1c1b51fb91e6603087989df3168c8594047808e472a488c397072a106417984428ffb05a42584137826e1ff44884ebd82d23aee2578627058924462d482c7116d23ae1ef850e8ffb04dc2d287fd058e22c2401c08511d63cc447b48018c420afa3fec7fd010a01fc16388010b5624443cd8743211a0e9c1ea88030ffa200416385ab12221e6c3a1908d0f1e1f443b58081010a1314460849b0b6219c444f88990c7a13644494911810a020c845858d122120062d5880092071e5c467c7bb0cb1200616387fd010a01fc04188cf0b1e1e5c3cd873d0e861dac84683a707aa2004401c803113d20660b48cfc900719a428f480181020214262849b1032127c40184dd1001233e29688a290332064481483183e23f5a3fec5ab0ffa233a40cc4dd11e91ff62d288d1211614b43cb873d0ffa127e102854e826f04dc40c808500fe16ac2d28837108620741878333211504de40e81370b5620dc042807f074e1cec3b88eba826f16ac41b81371f9a2124042807f103a0f7c418849f0e820ea418283131d7a208a24fc7d1093e3f3442485f107aa04dc334851f098a137426c8857105218f433841379f9a212424f808500fe020c416881d026e1da43a083a70be23be43c78f429df33be43cd8ebba1163aea09bc82d20fe20c487a88230cd20204042849d0936101c20884c521ee368c414851f0a4204dc7a64ef9903a19a4042807f0e861dac77c83a8a1eb2074040808520f61da43c787411f9a212424f807f01060ea41d383130be23d0e41b8f430b46210a83fc82d0102021483f876921ea41ec41150f5905a0204042907f0ed2429c42b8f311052193c24d84c5093a101c7e688490cd210f440e846b07be0d1c23984fd1e1d41fe7e688490e82423440e50718c6e411e83f8f309f9b19a4040808500fe16842d38843103a20dc845879b0e861dac1d483050626208c7e6882d093a3f6e203843c9f9b19a42d088430b4e20dc845879b0e86021403f881d07520c4c411830521dd127e24f85a910913c2e3a187a89df3020404283050626208c77c843c893f127c75dc5a51085127e75d849f10793aee75d87950f4216bc2fa4ef9880e106424e882c893f127c80d88509d7b106487b449f810202142d288431d761e5c3cd87950f761dac3d086591fce17d430586310c6e215c2d688290d0213b4262849f10593aee84585ab106d3a663ca87a10be93a4e13782209cc300ac00b820c9cbb07c410f4df38c4a15ea6f7c5370b461572346c5f7224a1972001c0cf00061a326e5c3d3038219fc27f4dc789da43d26d5c0550241161e7648ed70b0e3a0a69dc3132255117623d840908b91c7e38f8d3b1be5368e25e843e9b3f03ac07385249b3714d42ba4d9981c60a4a3f6c24505891e4e3f68d070f26342a4b6ca5717aa04344b647ed8fda36aa352c0350d49365e2aa8d91a32e17d2697c0d920e133f620c84ae8a831504018469f8c661a7a675c2f12055338e2cb83948d4b03143524ce1879612a427f4cd18b520a4a667c4bf194133262ba8651026917960de82dc8bc7178c05f85e49983090412948e98b6e19cc3e787190ef60abc307856c82bf3f340af48dd8c6a14ac8df865891b723a446e847f11b523a6242847b11d132d69098658801f01a465a800f241a0d8c6f14cbd830a027a34fc69f0ce132de24884fa995712a40b847eb81a6338228ec40b0d35003e65a8cab001e042403480670a3a053238fc17f02ea34ba28ec51d0e3e335465a451d8fd614741ab8cb50e3e0d8c1ae923b24711fae65a8def19551c7e65a8cab001e1c7c65a8451197a37bc28d81dd223e224416487ea8e3f003c084806900ce053465a8cab196a029c007871f06ae02e41fe471f81e202d40538067003e004c282851b223e34240d683bb08ae32ec36a81dd0e3e1fac26b849102e2333c0bd809f196d32fe0348150997706b422b8128996b32fc65d806d196a3a7c6648cbf001e32ec66080cf02120d5c05c80a700da01ac02e8dab19c639bc780825d1fb61a8488d8cd11e15338e01180131e8a43541954cd1835a4502664ccbb00da20ba65accb500da0d5c05c90471b5532d60368cb4998f102431b869b0cad3306034806d1bad32fe0078cbd821232f2088c03d02f604420aec04302b932f60338069029932ee033806d19fd32ce036806b0ca215ea653d1250be53296156800a993b16dc2b547ff80da01a4311861d08e915f62db82d12279100e313832f8c4211d2007c32f06ae008c00f8013001e12fc25e832b0afa048420146d78c6e196a34dc69b086515f600f8013024201b4033857d197a0da46c8457d86c60d6c65d400f9bde003a201c06d00ce33046cd835d1b2d003e00784c500da32cc65f8403028a32ac67e4403828a1492197c00f098a0cbc2018cb3197e15f436b87ff0a3e051466447ff8dae131488f806706be113428f88e9028a334236bc06d00ce131488f806919f233ec6638507089e147c474457d8afa01b46d5457d898a447c035806906c60d847398ddb0ffe3a82201c069080615f41b18de3001e))) (q (q (ReplayFast.packedGroup 6 0x3aec30d816d05ba0afa0dbc2c92612060e40089630872200428291c91d02366c9768183128625a44b3892b123e18cc242865b0f6e1c544a282b5052e16144ac81b705ba0afc310829d053e11d497c812324da2582740c0ab017e0a3c1ca82550036027a2c2cf390c6610242668693242e1614740530581be181a6cdc62709560b124a1c943058e25024a1c485058e250c319865b0f6e3ce449482d1258a3f842d685bd1266366c49d4183a39220041649305059612141c18a37134e286c15a8f350f72060c18291a50ac64acc72e9194a5574aac3e751c990024724917530d92ba4c2e1638936a6130b2c51f51c99002258c40091c925c14c161658a48a393200424293052392438649c894321c224ba983c0df013d4c1624282c90596292c52090e1146d4c0e2d68f94a3930b1c4af896912aa4386296831321a7153479f8fa4a11318dc5c35087927224bc8e4893a894b43448694439900210e431692f521c21294906896325c246f41198383260642244948937210e24ea981c2cb237a08cc1c182c9256628fc50d90878a66121484350e1887208f487052fd950a260e1658982a1c34bf487082450aba0c048e0839526030f042ff52ff811a466c2ad85630602082c01852fda5f248940168245249a0e52844d08925f70b1c4b050898a6618d48449230a5f314d42ae855b04160bcc7b48394a5ef24bc1648a36a5eb12dc335524d87824932979c42702de12ba978c3c10729060e39b874f0305438630386010782400a21cc23310020e0c21c91bd094a438490682c70596257c4aa89612392259a870d20d12c6484c83e879721c21cf416491b3062628da8e4c31311b912963158647237e407434082b7094a472221cc801241a10e411988010706258c16382cb12be255483e87970e7a34ec90ac205123d314e639847718a510e61198801070610e480e84a712c64904909907d0f1e1f4480d92b30b7a18ec33982cd058242e6310865e8c330c4c7bc443987062004119920d25da4a6c21c84b70cd6186430a846b12c648541648a37148242e451d5215925e24e449990b9862641f4204847b2171438649789390626438221cc383100208cc94d920d242a28dc5208a3f12562914189907d090a1e5c3cd87510e86060e21c81830751485694d896324820b24319892f127224dc189848524294bbe3288574a54f4a9c56452ed85f20f241ca52478c4e0b02400c4bb02d2491a197c8010d0906de0db81b9037a0cbc16241b7857e0b0c31081b708e94bae16292e9857e06e40b852e78c9e18a2972c1c71c6d04660468f33087a10fc179811900614b8e26a8496a5c34a7494d52df817a0b72805c08d087a10fc179900aa5bb0bcc21e52db8f2e1cf48d948c5801e231243ec00f10f942a63b290a8a5b3039403d52d7858e2e2a96ac2c7172142262429088a5a70b1c5d552d1858e2ef25d4c2c717514b3e16682aea59b0a5c153439b80460e6a965c2c716d93326235846d0c46108c0988cc8a5930b1c5ca52c7858e2e4a962c63f05a219ca961c6390cb14b060ea80c0a57f182432b439b81720e6a95ec76b0fa619c265ac5330c6a32d295dc7550f094ae6326857ea56f0e6c95ac301254507fe0ff81f30ab9366e3288d9aa56724ec1648a42a5634a0c91ed23d0f9d4abe311861d08d54ab6182855aa5571eec7d252a9836e03fc0b852a785a228b2952c30523494a8e179855aa543184421a529f824611b294ec2cb058e259a94dc9410592292293ad275127d4a6616e82c093470b2c4d152978596268294ac7b90cb14a4e3dc865ca5230f542f95271a4e24902947c2cd02ae0b02946c53523954a2e0ab82cd0f024a2614a82c0a50f1e54942c7a10be54a0e31d85b70ce14a06296849ea4ff0814884527da21217d4112856ca4f7192c235527981d60a4a93bc2c91479472e324857492c7258c8e55273859649ca93ac2cb058e2592939c2c712b549c616582c712d149be51a82d1143949b610882b2983b13242668c1ca4d716c42de8abe97a311fc2448bd0a4d3102c8d05267886611641ac850ea4cb00c414f9263884618a2930c6471f89438629690e10a99425e84b8fc498971354625525fa1a21ee292ec2cb12bd496e1658944a4b33ce47e652578a5a402292acbad15c246544ee5253856a052a928c01b0419493e3b1907aa49b0f343014faf9f5e10e2202c515080a1972870d0e10b1d1f263e4865a8ad70cdc2b5524b86223dea924cf39246d42963aa86372149491e25786190cd53ede2d88fb6927f24fc1648a46a48b16342d892438f1e1f443395087a10e3cd2920c9430592292a91fc20b0ac148f63dd8fe6a477268c0868c3ca4731e043cb52378b6e44f2919c1b1018148be917923185960b1c4ae522f926e0b2451f522d8596263a40bc00f102d48ae241848517e9486e3198f40a42b428c3a78795086618342c75213948248461648938a41b47c416582c712ad47c649882c91471472e49e90f5859229123f1c7e321e946fe3238684a35303e409051478906121423b8be4a28307cc10650b9a1721e5a3f1c2cb058e1f8a4b1c2c70596258a89fc2790bd1446e24284771529445e0d881e2a1f7120c2428a5ea10f421c2c750f58fb60b244085035818e40d2671c3cd19c5327631d8c9ca1670f148a34cd581ce078a22ec63708b933062d28cc08223) (ReplayFast.packedGroup 6 0x1e7a9dcc5b10c7e19c2467c63326ce233c3e753b789764d429dac3cb07294ece1868f7aa76314d49d446c985360a64364810ea75f0fc42ff53ada5de1bfe13e8fd68d230d1c1bf41e783ce1a4437f8234a75714d42af53a9868e4bba982c23326094e9e2d39224a74b188434153a38b4e158a9d0c40b070a120c18683db08660e949cfc7410ea54e7684783a4a737102c1fa539987be4e5e2d885f2a2ab102c8aa4c3589da3d32584c6390c6a2c225eecc3509122f729cac29d057d23a631f88e8a71f4e3c5b553938c6a2b0a87dd0fb14be2abc2418a84a1f74e4c87d8489149d4e4e52a848714f54e3e2448b3ea28f0f2c2804bd3a726205a00ec089003a4dda5e8cbd3228e2f449c753919e3238e42858f2097c34dc415f4bd397a62f849c84bd3983e30cc2408bd297c311ec2438be0a7270b1c43e539197de11e4627538f984e11f45ed538d87964da29c5c3df07ca29329aec4c926b94e2656484c9153d4e1e23f8a50a70b0e5c9c1c3cb079a425a9c0c5330b5e162a9bfc6390c6e288a653c3dd194d4df605a84ff0ffd4d2e1c2934aa6f706cc0c95379898211129bbc2c10586022c9b853758112022c1615373815a13ea9b8c29d053e00c2830c08920c103660ed819901b205329b7c65b26db18e431b8ad6a1530e14854536b84f21a0a9b4c2f307294d9e2d89216a6cb18b414e853b0c514d8e1c2909ea153131c8548f30a21f14cc2de910f22794d86266847f0f6a485a72dc4c11cb54d7e2db8f84a6bb0e14996535ba24e3f9a9acc5b70be54d5e2bd857726ab0f441a6535389824d462d390c8a69f133423f869ea697104426a910d092d4d1626a8670a66f104497152dd866e327294ec2f307314a6e99b839905e60bfc08c818323b6258a920c2c71695396e08e8444823304641cb92410cd2396a920c11903060e6417f92dc8233060c20c84b902324bb496e839507820f34999934521aa19940a3837e92070b447f0439b84de180208cc903266e0e6c0c18399005e006c92081192535490699b839905e60bfc0c191db24814a665918b9305a231c2920c9032539411e26a84c9189d240e99b8183208e0e5c48191bd1f8a18841cc801b005a00bc1cb839b2482046405e838302e20b14119907d25661e5c3dd9086a4830bcc17f91db05e60c0401680bd02e216a4162924d048a15849094903a08e4cdc1cc82f305fe060c8ed8399060200b40178397079a02f405f8f73070605c4920890325664a6498f53398cd217fa823d3370736060c1658397073200bc00d933926963f14327863102320e0c163895d12b6411c4ac5339a66e0e5c0c1934b266e0e6400d802f05960e6c0c1934f267204662608118a69f4cdc16581830c5e4d3c2608ca09cbf0f6c2874ce99cbe08a4674534f872e0f341e08f7307060b1c4ae895f12d2256c2d38e8109924cb44b053398a5a0b1c99c8968a69b0b34161534b897a06da9a4c625057d4d1e79f8656a68b12e420c843d21aa4d0e179934180ae0cb299fc5a723494cf6319863518294cee3288628a67318cc804891ea66f060c03ac62f0b5201d2947c05900aa110a7d5d28f1f554cd62de8d9b1f8244f2999c5a70bfd33466688604920718cc4818d9a9f033e047d25331a25a46ca823c47f208d4cbe25f851ea65b366c7e09316a30346048d9532b862246d48c0d1810f094ca625f817105894c9e2048c46a64b0bfc2355323831a095a0c1c5a903054c861898a6ea63f3f5c2bf53038ce24c0c287531d858e2cf298dc3c1072d4c660ad86db0d8e043a98bc5bd0c7619c2914c29724514c5618990d0a6270b1c5cf5311858e2e22987c2c717414a663109298a61b08cc98653018c9618a20c1c18326014c360ab9305852a0b12980ce5b072d060e2d48182a5ff0fcc29252f98032086a936c4cd0ce1499e29586351e81498614b86430d25473e31a8a2aa39312145544ff79fee181a7fdcffb0c0d1d763bc875d0eaa18f420484cd24cd12ae2558628a3170b1c49c50e18ca20d1c23550d38b7a2aa284bc6470d01421e31a86589d7b12ec75e507785fe473a740d2250af23eec3024c4988f612146244e5b879a4c026cdc5330b7a16224b3c3f30bfd250e39e854c925f0f340604585896e407221cc051013d060e046880108723a040c1901d094e0b0c1628625053a16144979261072a008c50780c1260a0952497ce8105b9161605480bd072a006c179809f04ae156c10641838306200490641839002258c21c88011d02060c19782db128646f41c18585125e259c495895d12c2251424285330c6a0a5c32d87b90f2a1bd42c484090b5a1f2c4ac492f887220047408183065e0b6c4a18585237a02346cd862d0cd60ad425382c50c420a7414f8fc5072a008c17992ff141e030412a80df058e24dc497918b1259366e16390871281250e04684b7212e0e5401180c1141e0fe483b82548b0b060c21c91bd10023a0416485850c5a19ac11084a7058a188414e829f1f8a0e5401182f325fe0b2c15a8a371486286c4d38a3504220c3472d45858596292451f8a41146e290c242831324be3eb20c1c1831002258a0dbc3c10a3d060e0c188010872366c97681b70b0a25a44b3895512ba4bd430a862d12be14b418990d308f611ac4ac4585a61a4bd430a862d058e2504870847b08d624ca0dbc80108723a040db84b725ea)) (q (ReplayFast.packedGroup 6 0x2d541868b40a9bf172c2cd54dd80f60532a6dc11d21a953662d39480a9af17142cd52638ca2498aa6ac08901160b1202dc11b00b552c604694b0a9a707041605011a02212c4a68c3c50a0151fe316904a82cf059ca3f54cfa02612c2a66c26d04e6166a9eec0a927b9532ea4f94ab0c015326a55949ea98f169c2ae502d808240b2a62c5a705ea17fc2f6933f0ca2016419582f108e934266848e7904523a9aa61c763214d530602c855aa9630bcc018548985e649341c94bfb987e2fec63e529981e204a25fdcc9717f6306c9d08c7085ff0bfc1c94c2b8a6e522257bcc2b25320b4459484c915ed5176a58945ca97f2d3ca53c2c714bd5176951809d0136169c3169469267e021c2ad85630c4a14e429d8249049a0b140b294a6a713189c312945ca1a73cf491a84c525361ff49c490d2a88702a4a2154bda3ea447aa5dc27b043952e613f85eca96f0f3c1a7400b9c72342c7548de3001639eaa53cf6900620ff405b94a6a6fb3da49be8030a96b04bc08353278976109c0b3932729674ed4259532789765234257839502ce3da2616cc27264e30b2869d0d315554e269c484c90b7a2a72a58c5a70c5a417c029832b0b4e18b4a34809b0a721574126949fa93e181a4e6c9cd058e26a2a57ca61295b0b1c5a854ab815602b42f65489a912166aa54c3c507f9529e2f68604a94b333422b8cfea9470b1c54b54a184fa0872a4fc3fd078e1802623c3db0a29307e2668c46983b307460f549d8656526e29c855c92172b842de8ade91ff242c47f84c711dd5266471847711dd525e15a8ed283ab33b474a82291cc505860b0811503aa0642615cc2b173d521e4de8bf1858e27825eed48717e22f72a4ac2c721f5512e1638a748a3b1974a38851d28954e3e9c78b4f16ea120c5cf538fa71e121c2428b44a90f2fec61f848318f92fc6243848517e130ae9e59486983f307c26a8c2aa7972e4c2648b9e95ef2c8c5828b0d15ee4f2c59454938e321f3aa48c4bf203903f607d80fd0c5151163199444a91f06d428052c183b64b02a46c4bb0959522e7608ced1d9e35441b087aea91314dc31685a50b3e0f342ad82f323ca0e4a7bec2111ef9521e5b18b9316ea4f2c5a75485820211c275fc3371d7d520e26493ca98eb28141088c74a90318b4a34547f884e12ba9c9c6591fce4e4a948c1dd25221492a3ec2c71381277e16389dea8f729c41ed8a5ca8f329245658287137951de51d82d1144548f691e9216a8eb026c12a54738cf618a2a38cb95058e2a92a37c163031a03041398254a5471694951946d8c5a4792951c2410a6e16942cf859b079a4a8c1c9546b8b4a51a625f866a85bf0b7c79e4c23879e0dfa5f1cc23090e11ec5f14c2397b2120461142a3854610daa33c6510aed04669e88118a8cb14b48d7546382d212ca895d12b07e9518605580a905b9517e28f852709ce077aa2ec30326e1516e1788350a8b314b42c44745879a1d12a2bc27105b951561638a2ca8a718e49985451881610245bc51278b62449c7d2543f862650faa27c4dd214151363e792c48ad716bc2b5544b96ee51261638a86a88f13647a652858efe4a12a22c63d0c7e2c62890c63d09aa10448908670a88702b4281544185b6058c160543f86222f32a1ec2d90ba61a0aa1dc1dd0a4d46162049184984f102c2088c26a6d70b649b582bea873130421f4d819b020fd2610c47f184150de2c48d81093550d632886290a8314fc2a0543382d20b027edc3051fb550c65488f9715013eae20587b90f6e1d9479c8fab093150be3a793028f9318cc3e4425f84be035c38252aba5563f828c8d1910f6d50b60b4942d1e994b1e9638aa2a85b13bc878508188fe4202a15c6370c722c42a14c3051cb5509e1c18496a84b023c1d45423852e18fc3c05421899245547f28f9e9f8316c49dc8fc10b15507e1638a28a83b17348de8601207e17faa0dc4f50d014b6e96d9402a45318e491454198f724dbaa0bc2a51e7f195c79f916e8d370c4c34d512ba7d244aa8c3d2bb1a752f16189831117891db68c3879e89af028c3b684d69b230a1c6c8916ea82b18f420884d5224219d29fbd1bf27ee13ea3a2c08d0e89504e1638b6aa087405c0ce80d52085504614b86450f010a6e20a829b0de93e2e14b86451f163cc2a07cfc322dd503623b8618a47348e4a01528982ae4a22a05c4c120b150263d087cd0bea0b7c33b510ba2161442622c4c9099a3112a03c2c71575501631e863f1445490e92194038a5a162aa00c5af15854ffe1638ba6a7fb465c2fb53fb8a66190c2d793f9842215b29fbcf8d07a646fa9fac3cb09f54fce83d93f19b021622214c02f08514fbe21b92bb23654fb652b82c7168d458e260816922c54fae1c283a4a7d31d8c3be53e785f60d529f2c305240d4f8e1ee83a4a1b343643b453e184fa47429efc0ad0a01420631b9080a7bb02f41fe53db866e3c22346c2870d191ea63d4850ea7b3193434153d7817a10029eac42125cd4f4e210834106054c0e3ba87cd26054f362fa87a1279a1e7a9e8c3cb072d4f3e1c1907aa79b1e5479c910ea157120c8558f7aa7970c341ed848327933e747f653038c7a133498153c78b620f947c247a98ef21ea29e2c3df07b62d329e1c053032d4f068cd855aa77f16c49624c299fde30249cd8c28a77b0e148ce50f1858a43c416053bb8ede) (q (ReplayFast.packedGroup 6 0x1d9479c81eb1e623fbc7f082ef204e3fc23edc4550c7a133428887750ee61d3c79c81eb1ef23f84175902720d11b660ad880b00d2019c0a681c30db2197c48d46d9801e231c477889d00da019c23f86d70f721f043a787790a22239c86a925311c5056e0ad88550fe6056c4778109113a007c009949911c6048488387550f8223bc05c80b50a0202dc36b891b1bca239c16e90a1042b05a4923415b821202e405a8501113a01ac034801f0026056c090817323ee13346658de5121239e46f08ed1028a003c71b80cd0db253dc1348ca5042a3a9c727824d0f5e359236cc4cd0f9243fc46f415b82b653d4413415b8fc2239c05c80b50a021f6c0ad8de52439056e3ed82cb0c7a227423f806b1cf201a46f0806d1e0e11548c880b5003e04740b88e15034a03d47e886cd0db2056a3edcde5113a213c23f87ef023a1f6a3f7c89d02e61fba3f0c89d017202d428084191042379440b87e1109e11fc84987db0fdf3d7497288108fc3379420c889d0fc20b2c84987ee8fc318f4036806b00d211fc7838e791bc211548c882cb0832424c3f048178832205a410c419017202d4280889d099a205e64f88269017202c32586471bca239c30f91f3214201a40338f5d029a227440586470c9637944738615003e004c09084b9001e230c65094ec90171f8c44e880b1056121430f8821102e3e5c4454821a126236a40bc89d101620ac2428651058e20ec41088171cb520ae6a6882b05921fba415c80b0c42187c05c80b510ee20ac43988ed285a13fa43bc80b0c3e193c476882ba1262422405c82b1a9a202c6f282c7109d20d6310861f02d2420c85043e9876a07241f4480b9056353444e80b7016a131440588730c8e192c16e883511de0b447714873a23e23b2405c80b1056227422394e90c9a244c30f82b510e6227426388fb098a01b443b90a124423d74710487780d601a422b921f1b75202e44e84cd0c8e192443b84cd122a01ac03494ef1015353644e88b91bca191c32588bf099a2242415c82b1a9a131430f94fd098a22740368069112e131c236889090570b1c41552539ef223fc28a482b9a9a131444e861f24a621543278827098e20aca7ed0a10fc5494e262889d00da01a4266846d104d104e078841308b5353644e86310cb61f043bc94ff1a9a53f43dc874f0c3e54043ed925321262082929c65500d2019c88392530a21540616394ffa9fa2274318861f29fe222c84987e2a9ff195432d87b90e9e01a403391072996494e0849252a9fb188405c80b500da01a48fb864f08da13fca1687e2a4a7070c92954fb870616623f9c11d0fe553e62d68578a9ef01ac0348e79055a37823f9c2cb0fe5327e8508c9ea9eb047464f54f388121162a78c5690d3d46463e482ad1b83464436b48ff860a0f541bc48e7913a23fc26684c911cd202e6e0880aa9df01b403584cd08ae113c48a880b042239b2461c8c3099a231a90ec11d243953b605c80a700da019c200837ea9d70c8490354e992361334476483590ce133443b4817860a205c19088dd1069535e1669432a99712147f154c584064422a4ec64f00da01a420f84ed08e9526e2fa9125a24a1962a45c4b9095951be7d290cd0f7149f629587cd0f9e1f443bf877b0d3249f2a31d09104824d22848c5a5212151762d3945586424692484c44711b6237c23b8908a6fb1684a6b53538976518a849c4c121253a760638e9c82cf12ec0b3418b8b56062a877c4b921dd462625e9188a44f0184913403b86ce00ec03951438102450a99ec77f0aa9495632685e10d0544e6a2a8ae0a1a7169ca0e8fb4a12b015c195504b81d23f7a7fdc23905853b162e890949c0709cc89c4d4d838e1442632cffb0bfd30ae12282c2985313247cf4c1f905e342a00ec0af01620b7400e4c1da6e200c408a8165084652d25fdc539063e156a5efd49d0ac52f7620584368fdb0f041fe418b8a7608242ae4183a6a64d440c185350b4e4cfc912820b06560bc4104945d097e008c01482b50fda0954a4f86070472076c07294611fae15ec31082c1031605523f6c291048a3eec2bd85790c42173ca3787ec8307169c316866b097e169c0c192a329952bde8238c1f18c9060e2d38bdd0412082c57b8183118a156c312853929aa434a5eed3a315ef51743168c1d04163d5c1958af720960bc40b982b529152bde0c185a70c5a3074a34824518560a3c25d82b50a3a2fec57b8eaf05ba179405e93dd038253123e1c13f08d90b4e1638a8483074d4415a84bf097651740b992a305a6060c3e184f917a235347628eb51da201041d0809705da0ee499e86ab0cb61c8c3dc8389070e1d9424a8e03030e38940d1903517be30a23e1c2d317ba082c1049207097e12ec31285390f8653549be50d3a6e200c40b287ec83074f440c14c05806205949bb4bdd85a64e8a3e1c6250c46059408a94b48a3b2f4476942d3980a0bc4179830525460ad425f84bb28ba169c60e94cb048a3d5c8a4851d271e0b4c5ee451d8a3a532c0b9925505a705cc7418ec11d92398c6768d512936434c0418065076e098c06282d30f861ae292ad2552937161c2fd948a983b169ca4d8c058b4e5174195820b04ae088c02682b502e6398c7218ced1aa2089c3524bdf983a13242668bdf061a3012a73ce511a16089c73d50d3858e434aa72c2bb0321538e0d990f0a9c3) (ReplayFast.packedGroup 6 0x4b4083553f8446452412b553d8d7e489ca9dc00d067154e67218e63044e33b2a9bc2c503720afaa9ac1d90a4954ae0ec85208b9347ec2d0862b0b923d3ca95865eaa6710cc79c860b0ce154c606f94a8aa5f080c660503d89fe40f4060552d8b4253342e58600aa57192c1e293dd0a01172631585a10cd617fc32f864b0c4217248fd952b096e4494281552b8b42197c32586210bfe17248fd9529a24a1402a93c4332a4b1d4c3c1854caa472d241638a58aa43181ca8fc0e32a3b013403d503ba1ba0ca27aec4a11eb90dbe1b785a70a6a1734326903b0ae90dbe29a85cd0c9a0dbc2ba533b882e4ceaa8dc4bf03ba42f28bdc5a922f5546605880a5010e022c1498254aa2f02340459030aa2b0f7c28a4d1b881211ec21a471f8e3e346aa67c32120b14fc625e90bea083021c0459040a04b0e149f8849686df029499f85a70bfe0dbc812503d816602bc0468089299d40ee05980290b9a1ef42ff83f3069937a62d2903a9aef188431285749adf021c045915e9a6f40f42ce4d119a2235ba699cd331bd205ec6bb48bd90a60b1c45e4d159a6e34526f9c6211be51b0639886c0aa271894a6a55118cfe4dd2a87c41f09691be637c82a6aa1b16a480e550b88220e14a0887970b114d1e9a391b2aa13541c11e8be0aa0f00c40b79376aa0b14dc0168241053e424481982c5079a05bc1c9550381160234819523f8b560c9c91f550184823304a7fc25729fb037404f50e58c5a43923e5c4ed0f954ce699c851ea9ef47ac5bc54f5862646caa78c3cd201953be542831314e504ae078812aa9db18ac15a8ca8a9d31c9c3af54df8b5a4242a69c3c107fd526615292668dfb1bf42a6421784ba085aa37c52b24c14a660d592988077034401d54378c2e199ca6f542d83821482a07c4f51f8932b61c28caca7fb30dc9158c72a7f3121c9fc4bd597d648ac5ea53f9891230ba9cfc29705a21a5a701ce030bfd4e261fb8606a01314ac31a9008a6fb0e14a1b5369a81e43ca972c5a5255714f42cd52878c864fe2929cc9f1d261802923ce631b9a0ab475752218a7a17542cd521f8136096282fc62f20bd434686890a2a43b47fc2bf5217847a0b1280fc019203d47fe13d91d0a3e716ac12c51ed8b561572701c3d31c0547762ea9096a3234ff42aa514d8c9e13dc34244a5861a1292892c1bb29a5396620f82fe9c8339048f68cda9c83396411482271c81396671f822b1cb1420e0d2819d035236ca7c6d097207e3e32834c4c9242d418e31b84c71f05236e26088daa05318cc9985027a36a121c9a34fffa2e212f47f8c05708793e267bc84091f111c1e20891688de316c42c544ab89560b12377c5a504820b0c15f8625020632ac2cf45e987a617a2374c53d26f90a2e37786f10dd21c1c1454f178982110a780c5b70c763e12738c5c51d351b060d080d50d8137b62f185e707a61a126bfc3c306a535ee7218e95044a398a6bcc51f01d214826b9ce711e0215a478b4d359ae605ec0ba8d349ae7349c0bf8dec9a2b35cc68a4d75803601ea68dcd1b1aea05dc6bf4d719ae205dc6bc4d739af605dc6b94fd1a24a17da038c03900e117a613f85e89f37336c1b18e4a9ed703d40944f5f897a418a7aec3cb23a53c1e248817080e308ac038426984d21ada675c36f19d53b4605480bd07fd3a9e1e093689c93005c7244e4f810602046924e49805a0cb2392c7250d6938de025820d1c4316ac2ad4e158b4a52426f2d389057d09d606a902883f307e413a8fd69bc30f2417c83549b8f16dc91b8dbb850e1e926dbc2730f5a3d4a6b6c3bf076a143a3edc5a30fb535960308063056533f6159890900c2409a665c4b709ba12ba64fc27d044106de26d81b70959246e25c8dc6922b131c288491388fe4aaa487c623095e12cc18093b492130abc15981ab025123ee8a6867491df12ec80e48ed87960e4a473c6270c4211ba471c3dd061e237e2f991970a99236e799843c84bf0ecc0d7825e91ab1e243e848c7872212b2462c1af05aa1c12461c42308e121de91b8fc322111c1606b83b30e0921ce943858890ab0164a58483b88ee1e349cf8f78905711eca3740ff80d24ddc07f8030904315a4760400384ba000a40bc77f0e9e155415284368d2f18fc34b8f9e90233e6c219480d835a113c94c4807877647723f9c0e500ce07047ff47ef876e0bbc19c47e18782027c00d805119820e523edc5370b351f5e2e386008e67171c2cd46d9897233f2289c74f0e6508668ff880c83d70c842d591a482b714f4848412782b602e405a8501113a01b403580690db2144c31987d71f4a1edc79c91f7099a3f847838e791bc235b4a7b826908aa53c407881ab024e07ac10c472d877a0cf407881ab0e5a3dac09447d78a26227423f91f68a27227436c800f02b602e405a850100d2019c3eb87db099a11dc6f28ccb11be213c462814d21aa070c47d87e1059a1fbc28987750eca3fbc0ab87f3248e11023f9c5130eea1cdc18288d507560b2c3d747ef909e11dc46f806d00d2019c009802107aa0de4190890f100e08341028e4908a236da3f0c06d00ce3f843e987791ebe0f541bf47db90161f6a3ebc6d902b602e405a850110161f5c3edc65f11d91f5e44e806d00d601a4033805d099a18f46f28ccb1e0e39e46f08d6d0fae00dc22a80f1029a070c3ed88df21aa23ec28887750ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x13047cc4f5b843a452429d855c9e9b169c9c448439fd21b5a41fc63f099247ba3ccd1a7252511663dc8fad157a434cad24413953e3d344b142cf8c924a347469225053309f44184213aa4a3de20e4cfef02f224520e2ca811522102431b817d1556121441f8843148a196ca6587b90f6e1f040e381c9038a1d3c38a87570ef2346c7bc845b08b2104c287804305d6043c1d886c30e4e1b2c34586b71eb61e641098299059d40662048637090a196ca6587b90f6e1f043a787570ef2346c7bc845b0826143c021819f021e0354363901881db01e404d80eca28f13147ca4ecb87ca3b2a87ac3810dba0dfa781c17d1e062aaa7caca451f2a2b140be95b51556451c3e987791e0643d28a3cac902fa2aac9538fe0a1eb05f422384f9155643d454084770a1d43d6a6d89629f2b05f4ada8aab159243d432f8ac708fe3e5287ac17d2b6a111c27c861f0c42111c0be90f5228e24f27cac17d15561b5c34f87c10b5a1de42d48f950a1d56d60be8aab15223e4456395b52b671214ad955b7823e0c8c22055b5948a2b2495387c8ab672a04ad8cf9712c53c0e1ef8a6e82fb258c0be8ac70c5612fc33581dd1e0556be0ee84bf0a4d49f62db927d2505564e18d843c82fb258cac984c52b622b2426e8a9f09c62a4420886370cb21ee43b2849902ae05f4540862f097a19ac27384e9108221148a7809b0496030416c82c282fb29bcac995b11592137454f84e31522104431b84c508f6196c3dc874f0eca3e4cab58499156a05f4316893d097e56bc33555b1ab26131491a866d254e2912664c651068e3322ad7c5ab14de4c5455a55ad868e194420b846a93731a344dc55aba1de3a9c84c5593ab2656ac52247b1890e1ec2ad5c4bf19f556a62959286ab4f0f1c89d5593ab261482ad2cfa51591568e18995250c313c0e2d48ac50cd2406c2938abd0a420f542628f011e05564e0ee89629e0747ec5644d7987a6319267dc2c91279129624384a4993333ec7814c979af20ffc28f4c91a976088c15f49a994ba296451a8a1d2b2626a2647cc8f192216f464a4c8f8b6216dc6474c93992632642d78c96851708940f280c9007e0a2aad0c5330b7a15b2942c5b1250a46caacfc59f0b3209e42f5476d8eda17caacec5b711bd380e7018606ab3707e4accc22104f60afa924d2490ef9565e1438e949b030e146c08588ab2b14ac552559385a2371aaadc5a32ab508be37b822eab231e8c392c77b250d0c6619a847085471d3c15186f48127010418c8725012545f6294860922fa166aac7c20d0b523fe2818d015206156367c882b4ab1718dc7d841cd833e07322fcc5f90cd5562632684e70bbe1a0266cc035007e010466c42fb85f60d32ac3ca572b0b29341898a4eab073f0c8d954e98b62500a245c3bb0a12113419c94e9091556060ca804f032550ae02a8051032d3efe02f822904ba3efa9f7c31327dd4bae120950525464baa988d00329720afa964c0f902e146de0279306a3630bec1a851898b8e41aa885c4c9221541c61e691d2a06f2bdc63e4feb88fe41c27efc5a50482095a637c3df0be531863bf870d236e153a590ce7f1caa089c6874b1f8b8e1a0a58ec5c502b52c4632c8feb045d2c1e2e59036954b0c4c2a6486990d2003e552800f0c6e18e43de8b10801f003c552c633154a18cc964486b868e3a32007cb1f18c217348e3800f10d34c4454c400f8bbe178431c800f10d621a4a158aed09c6414c1a3846d037a41541f7894b83c21492007c639164218e456c85df0bc218dc31c800f20a62c42007c6370c722c4433f8639160e003c164886b2362252a583c5ad0c7218241ea85f30f421e542c582330b5a0f542f987a10efe462416d886b10d22c1c0608fdf236a037c12a85ab16392c7e31a8639163d318631a86390baa2c7a497c08d00d609f44974c5d898e3172621cc43099a3182631cc63188a31ba9fac1bb27e955fea50859aaafb0cdc2b84cfb86ba0d9c67d557b8b520ffa24dc385221a126a46fc52b11bd4e761c2939d0e0d55e661a8182aaef16bc2f95575864211043119206aae7187430f8f7ea827504c53d557182ca0b141248190aadf39ec1568de2aadb0ac42278f9eaad711ec30c51998b4a4b9412985ad233155a6182882aa28f42849a99125228d559e0e08500aacb1694120859ea97b202ca5e513b84fe44eaab1c5e30bd60f342cf556181563f5aaafc47f090a2d9a375c2f106991a9e37586a69f673ecc10e4d7581ca35d2aaec3b1033e0d7c228955d001254f2aaec35f033e11447a34f5b87620d647ad555b8a6e1582aacc5a504b13f7e0758fdea44f1a0430e85989fbf09cc7ef4f47a44e0ce2038c0cf00e11aee0de8134867706ac35d42ef85de0cea6bac3731aea3d1aaabc06701c6030235dc08304ca1aea88ac2f722291d863b0848ea5f34be403d555589523dcaaa9c09b033133d60608ec51f8a0f14301435d86ba33d41b08ef486bb0d641ae8d02aaa32e5c2428b6caa9f08ac7284db388c211947d94daf9b5e141c6d9554d9e6a2cc26d0c52b0add365620890249a332da45a9870716cd344e6898d949a2f345c6d083a11a31345e1d1839d1a2d552e01781fd298e0cc21f6c3b10a1a0d7c1f6554989ce3f12aa3c9d9058e26d2aa2c04f0241550e02c83308e93015c09040d181a20dac1f6874900e555061638a56825b) (ReplayFast.packedGroup 6 0x47749708635293551ce6608fdf2ab6037483a52e3a7ca14dc3168241041608249b88be1006242d4806810528e5477697b8621052a189c16482c7125242442d6956504821694abc82c3059a1f1413f92e323ba1ccc49d893f0c8624741088287055e17d434c871aa5c70b24163893512520e0c93885e5258a1f343b292e3126e3cc4ab052e385920b1c49a8383203a12f4239920d08ea102c9718932aaf30b241638935053e18843138157057232ac95491bf24e24484ab0c46f12654bde31590912aca09042d290b5057e54dc13f866b05ba129c3238f370c51434697b82c721a1519e18793e2984b309463c8c5b08ee30f2807c5a50a8a08fc2cd4c0d8482403a5e4cd9d28cd0d865e48bff06223032001c3610005154629582050aa155762a185451e99555e1ce85889e773cd479d92c4a8774a6c67d4e359bc614346ef4507a87638d42839390aa63558403d548b840a3942a1dc509272150c608a8190a83b107c237540f9dae208473153f5952e11ec5434c93a6e243c2647c6692875285e6478c92876f0edc50b87eea4db16ac936818b23354f9612087da9b9f11342278dce8a2711e47bd851306d94f0631d84c90ce94ceea669278a6530f7c2fb5327890a3e4a992c0e10d79157e101855ea6430ad40a75303879a0e4a97ccd2f04a149b6936855aa57f0a1c48e52a7935a2a0c6e38a7e82a300b400d8120803f004c00f806702a149b684d820b0ac5497e0c593c08ec31d8436a520f80da0dfc43e4151824205423a4cf770e9146c620b90f6a34f031c04a51478526094288bc25104463902875cb6f0b7a2dc2868c2cb12a942665538939038e2902277c41f222e078c27784aea0ab04bc9115051a0ea09427ffc62108e13fa65d382c7156d1f2e2e387ca8203040435d4fe3899a397a58dc6390c662c6a7e9c52d0df93eb6a22864516753e8616381308f931f241708fe29f2b2d041638a509ed7131c1ef939c98e32bdc6384f4d822e047c0184f29897256aa791c0e92b4d3c5e31d95a08ebb11e43ae4f0381aa55721f6c0d507d93bae31e926c9dd318bc99d47e181be1f820dbc4b7036d2b160158ac4957b2af47da43b7876e483a420c6171081003e282800e9d03038c97c4e718a2e54c22f4c67f0bd1393e1e090ea900f113440347338b421cca00ec029003933ee25c909899f3168c8284cf38c9e503a678c5a11ce132f603f8e4e9933105c7ff4ac981be41d2563c2f926492b1600b9326957b47a4a0e4ab5896e4ca200ec01500392aae2d38e80953f08340f991749523036c83a4a81882e3e5ca45817094df036c65e44a989524fd252dc0551f4129160d28f6a945b014c179832c868b0fc42d385cf068a3a021aeca2d06ba0d8c1af835b19e528b65168a4506d20d9467c4a459dd20dac6784a2d99323baa422c4bd0a3d210630e86252361116613d8220842714ac23d821288270bc47e941c586261214868417d8912397c3ba87770efe1eec95f91ae826305f45558cfb158e0714548847f026218dc32b87c10ef2245454f89b9158a258c7f184c525361ff20e2c45913722b142098ac90c9e503c0988cfb158e05f45558841108a071454084850cba1f042d4877905b6145450783d50c0d07160e2896288b326e456284131592193c0988cfb158e05f45558fb50d0a2af426286352b663f8a209c17d155619b48a38a2d08261162516ccfb158e05f4ad98aaa88b333ec563813102fa2aac7f48fa488271324209413188b22a040988ab51e4633ec5639321215d24f6ac7825888b329140be8aab038e24f40e2c9b92b4a2b12098ca4502fa2aac0e3893d13722b1467d81c51502130408e90bf030605f45558a45038a2a040e3893d0982047485f8a5b02622a444dc8ac51e46210442290d3157a3c0c3df87b70e6a1d5c22c8f17060a3ca4537445982fa2aac20384191f4e131c54f41c582622a444dc8ac5148a05f455581c7127a33ec563842b038a131c9db8a9e826311643a789b9158a3c8c522817d1556071c49e8cfb1f2e2a040988a5b2af22a7c7ca8fec826326e45628a2d0c9e503c7918fad157a3c0c3e0877902fa2aac52281c7127a3e5c54084590e9e169c4208845234e04c426284f709da143c54f83d51fda437c7fb83052aae0e02098c64f281e1a14340846f0ba604c482a8a0f1e9928b67918fad157a3c0c3db8f3902fa2aac5228ac9228e28b49538c290825469e203862327ca10ca7d6c17d155629140e3893d1f2e2a0422c874f1e4626e45628cfb10822114869933f0ca2451c0c18305068e10cc203846a88b33c8c4dc8ac519f62b1c420884508b13c8e522817d1556071c49e8cfb158e11fc24294309e0733ec7d68ac6880b0b9420249b999f62b1c0be8aab1e462a042428a451e0626e2857d25f0cb93e561868a6e9e473c8cad88a909e4733ec563817d1556291423f86370cae1efc3e086990ef229bc1ef851505ca17da67dd1fb234e406c55e8ac919f605f455584cd1f2a42bc56285e30b6e3c8a857c17d1556133480d8abd0c76258c67d85a911de4c0c537905f153e1d3c3b28a811ef250347988fef060a0e7455a815723de481c31290aeab7712ec65055b9899a47baadad0e7212556962d4905eaa4b1c6415753898c8a0cdc29582110add33ee67d91a79f222a4267dc17d155611dc5408a450cbe187c8498cfa9f33)) (q (ReplayFast.packedGroup 6 0xefc2d68127117e1a04343861f0f7a224405c8023110a072c445861911421f6c77c82bb19960e4a1dfc47b1116072e25e8c9b1b450176262805d08fe447c448405d996616bc45785bb077e18d4262806d00d211b444884cf0cb21f043bc87d5014e017400988852a2a0f7c7e880d305021adc36f81cb02e6027c6064cb38c6a19643df8699098a32cc44e8c6f110932ce036887d00d211b444886350cb21efc34c87b90e9e019c2f983d506f2147c18284bd111611ec7bc41279b86371433681270cda01b4034911f244613148fa8cb31a9937166e18dc51baa22426e2cdc51bb201b40348de308ae3c226e8c5f11ba137666e28dc31bb222e4319865b0f6e3ce4036806b250619c4a7c88a69bb317bc33680b9016e406c45385eb0b6e3c926e2cdc31baa22446e287e29bab01b4034911f244613146598f91117132ce65992b1114d371683f863d088e19b405c80b5098a140c6e288b91b86406c45385b7097e077429383d51f09371623d94db1115370e45a866d1b862244a5e8db510f9370e45a866d088e21f40938db587e6019c9074db18c4e0a6412182c49b5f015c9e14d8f8b4a42c485a48678c6e18e44334d8989e21b626bbc6250c42189c2bd93e11aed32fe0338cbe9b0f0e0c7984d4f850e3aaa2d9d3fb277617d21ecc5b307b217ca699c5af2aae17ca695c62d26ca4992691c53b03e21572688c64f287a41ac2ff86010d020b6c8004b1b8a3652a24cccb1b1a2126264c8898909aa2662618c08924652c6e699817f02ea348a588cd5102fe38a2509ce81008e01940fc825093f738ec2868f1a8fc32a041624065809607c403295308e5b3bec78483591e311c0e5a686f3858e2972004d53d00123d1a360c07f010a34aa146ce271a9e05dc702406580ca0a321f3c637163502561d7839f07ce1c0c04a4663897a11122f8c5f108ae113c76c45f19db6114477045cb8b5e284a2bacf4d08810ed62088b68867b131419e85091b5d0cf66ed850b1b610bbe3148299884e1094018406580ca07c4025820d0a6a38da0d6c123033e420c0d68df4851b07c4a5d82230b9506865b982c71505035e23d848513f501967a580d700ca377c7a581411d9d019614c8fbb051a0d5c1b880d7034207c40fc8fd71cba02c405d80bf00ca198c1b88f4b0c0a012c033820d25ca155c18e85590642466c2ba92ef04aa19346978ac50a064cbc74a8ed71da617c461240659cba15940f88fd704b63ef41d88065029205046da8dd91baa021436082ee851b07c4025829903f23f5c05f820d05e61f6c1ca41a19bae050476040d783420dc47a5835703e20a340fc8fbb1fae3ef472e827d01ae38bc19dc1491d81035e2b28061076a0ec419d86f308a20cf4395872d1b0e362406b8d8e8e5b4a6471581491d5d1bce71c86bf82923b4a19dc3b10daa1b3c398833b08a20cf21dacda71e323b7c78f84510e590cee0308ea91d163b8c06bc0d706750a361b88f4b0d7e03540cf806103e207e47dd8fd71f7a096c13e87e1076a3c247458ee31e4a0ec404182e30be20a321dac0d5033e01842868f031d0a3b74786808305c60ed437992188d7f067c0d083711e9607c46d38f191e0a03c422881f91f763f5c7448ea504b609f404180d30d7e0ef478f47e1a57e3a7a0d0c7e106e23d2c1ab81f10406083c037806703f23eec7eb8fbd1cba04e4618825b04fa051c33190051622379c6ef8dd71baa38d46e28dc3076a03542f880650342020c7aa4b119d823df495f8b1108a23b4a95fcea51e063aa27becedf1e063b8a588c2e313a62e149b68b108fc3050c0a38e288c2f012c10645cb83e2012c033937517c2083401685390b56497ca9844a78d0a1484791851e871f1f7c3f18241094e172c312861d0a6e14f485a9537071e24fc82785c70c2e1a049c18cab141e398466045cb894e090484887330baa4bda253c92b048249c449482d10c7e1f8484885ad0ce61f3c38c84a72a6e0a542e58b1d12763df448e45cb84821f8484885cb0b4a24fc95f9562894f24ac3f090910b9649c4494863f05a216b433987cf0e324b8cab282410fbe1f8c16e80c1057e0b0c14a861b053e0a740b883912a0e129c48e8099181a3df42fc92b3257e24fa2e5c5d90b964bde1c7893e8fc309042d286250a7a0afca9b838f05ba24fc13f828f0b3a30343f08602a5c755941e690908f770144106461792764b841c7893f048216943ef87e30b3a1f6c84889390c4a187415f953724ce080c6608a0f051e0f2c7e282dc871f24ec12085a50fbe1f8c2f787bb0c4a14dc85a82bf2a6e24e430b92e125c616b42db859d24e20b64933820319823f7c06e80c1071e540400b8170a5c74b8431a949b23bb499c84bc2812a5d185e49585ef12761eec2a186170a52247414390970bea1e8c3bd92871251425e12085a50b5a16dc2ce92712706425c33584a107251eee495956521220f342d6893b0482169449f87df0fc64b8c49c91dd0bea1e843d1877f0f7644241018cc11fbe53347a980dd01820b6ca9b908705864b840b69578a3bb55943f18281181a3304028820324ce4b8497b91dd07224dc295fc92b02b6175493885ad12524b143e8869912564afc2fa52e3925624fc9f285ad123a0a1c2fa879f25c63ce42ea9271258a24a2971c92b127e51cc48e828727ca0f342d68537011a1f8c49d92e30722) (ReplayFast.packedGroup 6 0x236e00988da97c3004c5f04c9b8026379264bc0132095323e0098ec4980b004c6024c1d802630725fac01325812fce00994b097d7004c9b84bd380264dda5e3c01320152f0e009919a963f004c8d64abd8026446252bc0132251283e0098a0e83bf004c0ef4a51802641ca4f4c0131b512796009903e9297004c800492d80263d82060c01301810fbe00983ee8063004c01848ff80263cca30cd4a70426550430c82c7038a29322f8c5c7048217c245fc3851de112a62e390910482189430e904f058a12a434048b98b522af2448c39d1f05220644e8b488ccf08144f24213a3f6084a17ec7950f15084e17e88b9168e23a44408b4f167a0c4c4488b410426333c5a48667157922e645c88849123004c44845f18be21a0245cc2fd114f53b4667489189c6414c3de82db1d8a209e1fc894a85fb0bf44454619858e295217ed1fb05fa23a444282fd85fa12fc45382fd097e186445a949505fa12fc30c882711690bf617e832907f6186445a8891117d229e19483fb117d2246a4a882690871f8c848461997ea2fcc5a3889117d623fc5e342fd8c321ef427182fd078e325a413c2c71171186630c88ec8e03131c42146198e0212fc30c47018e0218664968bd1114e186441348a787f60ca45fc8bcd0ff2229c5f7492d97a22fd45a38beb178e2fcc47fc3df0d1a27a2380c70111db2214474c953118f0b2c51a4885858e0b24496484f969e0b244b74827909e2f0a3ebc01328bd1c0638084dd106a05a4a2787fd0fae3aea380cf9527da231c380864d2b12209c335861908f6323c64b8be9179a1fe45fb83d5098a4e7230cc8e9297e429430c482780260e5c194861b29aa51049b581df0182209c23d8be9179a1fe46568bf6904f10241949553021232bcac587f88e03231c204832927da1c044138cb10cd623b423d8c8f17d222145e648eda3024902474cb3d058e2932463c32927da1c0465890ac910b22145fb470186264c74ac345938b8e137438285930e02187c39982bb199522fe5e68bf90ff22fbc1ef8ef69173213c52648b5967a2d3c9c781c5168922be3068aa4838b0c4c0e286090c16549a453c3df1de9228698a90a2913b08148fe4897870633c2448d22b17d5222e59f82c7149d17c682785f10e6522161c283d5263635fc9ce844d1dcd21f61c290e290cf004c2d085c70bfe16ec82692270b3240fc30e8b1e90b70f7c7614429805610a2427d3152525211e77e8ef3092a382a413ca5f149e2964ac38a5704262942405c2412692559210ac21526a51ffe31393528ff32f6ca1f8bf48feb004c14c88c70061164e25b84dd0c46187425685930e091f8e00990148fb7004c26e916d094e1c123ebc42519c61c123eac5d502b51c1626e86808d470c4c59f45f18a8623b22ddc5a10fad15ae26e8520877f13b4237421980263af4850823d053107b62ea91ba83a7329c32b41cf8a6615aa0e5c7050be5061623f9062824f0844474410f8b4a166a050c1d30142073a05cc4b721d902de25c90ca816b197c30f8da2814f385c66b82271c3501b6248839280d716ac82f40678c6a019a034c5af0261004e0098bd280cf16bca4d405d8be2374a00fc4c711d5004e00f805d0026211c14387f4804716aca48401f80ba479c0118219003e02dc053806d00d601a414982b520363aa48f082111b72114472b4023a3ee3e44011405d803e01b403382b50cbe0dfc1f9880a807711ec6634023856a007e011803b0026007c900403b816a029c0348067197e054c08e81e28047019c034815303ba1f8a00fc6650046213c01d889d0856007a01dc02300760174413848500da01a42368cbf098a042484e405d838601a403381528077121403480670dae10243dc874f086a04249048409090a1b5c3dc874f086a3de402181090f821de42238505004602d4053806900ce02e428a805d00761a8c362814b03c605cc7ee810f01e203cc69081851b5902e643394ca80bb01b40348067198a115c672401f80d2019c0a981dd003d008e1638012804318e4a4d40138026008c05b80a700d6019c3fc829303a9004e43e805d114e049c8f488bf0172004c010820d28ba477c99f888b2ad22242093c02300d6019ca9c87f880bb216c011806b232a1fe2011c0231016401a011c87d004636d445a40238ff2008c2f780b7014e0a4c02e88b9077e22440f68127113a11fc03580671a11049e0f683bf1122017445c80b70bde029c149802300d6019c093888b08f63422093c127117e07b402e88b9077e224431b86590f7e1a6425e851f07aa17cc2d686810c3e072a0f6c05d11720efc44886370cb21ee43a78127117e21f42dd84dd112e07b444587d50cc64fc418288a1240644ba3eac87d00ba22e41df88910c6e19643dc874f0b76049c45f84dd112e07b4445811d0fc507b6208863700da01a4033847b1f623de4084830503da0de22ddc05d077e008c44e88b9112218dc32c87c10ef211fc4758884877f017445c8023024e22fc43e806d00ce193ca4e8897223e138c44e91f91116121432e87b90f821d3c3bc8fed11fe143a011c023017322e402ec12723f622fa011c023114e049c45f864d098a01b4035806900ce15e4746857b0b5a228429487ff112218dca528f41293608ac3fc4023898a049c45f86350cb21ee43a78cb30b5a16bc457805d113a1ef434088910c3e))) (q (q (ReplayFast.packedGroup 6 0x2562100c8ff047a08020e7ca3b1486073c5235189859629b20b5c02502d504b614f812c95f3193c57c4219a31a08620e2c48503893eb631b8faca2d318ec93e41f183e245a257ad16715e9431e25d90c686df0dbc6564ac5805a2b12360c0810d810a2e31e956c84bb09741454fbf819e3efa64dd37519353d6e1378f5aa3030a7cab851698032552a65fd375197d45362d2950081ff4dd407f4ac78c962b1a662d37519892f869ba8be0839f19040e7513ba8ca409c531512f860e14bc2a65129a04e182c995511f85ee015c1985119869615fa88ac2db05b2295a1dac3b516cd41ae0ee84bf20d54386a0f8adca1a72a341638b7ca19b4b2c53e50cb897647ac86381c3013a14442628218a163536c852ca6b22fe2a6a84ecb97058e2a9a84dcb7d1a362db2841c5b11dd541ce19a94f29e7716c479d506d90d61bfc9d8506ba642444c0c95063883e136487050618c9a1f6a827ca27090a2882825c48508f62a2a81fc5b126c140f6262861f094d3fc67f88b82a0632ab42428a82990716c46415015a5660b2c97d500b868e062c29a93ad10d540060aa80f702a5233e467918b12bd3fc61638a929fbb0c849d14fbb97d604b40184fb197d644927d4c8ff087e564c6d64f8d85a226927bec05503213dae9ca87ba9c1705b47054d77941e0914a9b416b805a005c5f08bd3047205ac0604133853e108c099816b020d312630d8d7693e731244f94f6185b64532625c639239d2c5631a8b149887310c2648c4a9eb3102c8b44f55a39229fa7a6c1c1037a11b2664c4c5199121ae328886a992f4f7464b4b158c6e18e458a4e2b9c56094a7a3c0db04a9374e2628dd29e670e145294f23897a328278dcdad216d04b60b5812c9e2313141ea932e9dfb269c77ac2cb123d3bce5b68487168d3a261118e889de3014402a81989dcf14d474682f126ad3b86276906c9db714a49564ed9853212b2762c5ab28d13af632d87b90e9e1c3495082a693bf277c4dd4ebb8b563532759c0bf06a93a26744821c93c702ac05f840081af035c4f14eab91fe368e6d68da29d53070427f4ea5844655fa74dc3211cb53a2e4eb82c713650e6e10e94a107353a2613782529d0b051c7974e81870a3c4272bc37100ca3a3271dd55f16f611ec5b54e39a76a4a6a71ad3dd1f5138ae21c82549c4f02b405e81e29c3712f43178ca09c2f0f142ff4af5a1aa2bd48774e0b853212d2702cb9908fe2dfa701c9db058e26da6fac14f02a6012496c4ded815202b427f4c2f81524f7a610c3f107ee03024fad0cd0f9903b65fa80c1141e03b24f9cc21185d278e4f9847f13e926fe4df82c713c52f1e6f28bc693cb27942ff4c998cd2145c2ff47bb84a61eec12a432d99320cb26f2cff1087d377e31984c91f0537663348600865b0cb48d84dd5a53612b26e9c38319f537161e182fa9b8707040604ce583c2335a57cc4e3094d1f6e25b87da95eb0c6c6d64619897e186429084e907dd231e25f8619118e0fba2efc5e10bbe03024dcc2c713b1233e16482cb14811ff656886f3858e287216fc42119c9086e68594e72a9e086c75441cb86264cc2010c8ed13724fb457882df0c721bcc5a6887f10f628d43fe82d705aa008452c8b4a80433f9c3df86990f721dfc2d888cf2502072c0104a598b4a417a4dcd3ed15e20b7c10989b902d218e47f387b90f2a004c5a687fd059a085416183830466090483e8b4a8ffb3f9c3db8f391e7a48dc87985ad1692056c5a540138f6e3ce43dc879502d212ec00e8fcd098a428475e87fd0c4e08cc1c1943321e241f40d9958100263e824dccfe70f721bcc5a18b3f146a102c40b831316791bce3798fe70f6e3ce496285ad05a218e42be90f3058e29640ad89b895e3084ca5742df95ea084c57c863315a22bc416f949a95e316b42db85b115e2056c57945d78bae17640604db98bae47541e48e9a9b13104482b4d4b84aa3d9c3dd4953a31212a2463c4e92a551c0623f87008427084c46382c9042510762e385fe8427254c10995a50839254e44289529a8f37b43414ce38efa1dc4a0148e98cd20962253c4a70d01107620e88e9083a22125f2c0ab1eb11ebe0bd87ae89eb13d4060479d8f3a2f941cf839d1a8d2f9675883a31a911e766a58ec307423aca20ed1fb0e06084c6dc8f97023a10745a2879d169e2d0459e8911278a418c5a1441d842636e4260811d20c23e5c31789111b12424c9bc861f0c4e107420d8305203e0cb467180531fbe370c5e68bef17d22f947b58bf69b870b1c6d84d89a94e084c6dc865d0f7e1a646e14911898205a48b18d891b1e24426e1c2c714aa4e2c20285f69b730474260862f03ba19ac29085272aa6139cabd4db1a70e295245ac1bd08e9222e129825701bb037414947d783724dea30cc4bf0fad084e44591fb0c32084c45a8b468c3347ec10994950c31004e0098db09863004c61842ef80260bba14cc013053134460098d10894f004c2534575802615d26dac0132ab934ae0098d2a94b7004c52d4dad80263d326d4c01324d9324e0098c929a9b004c92f4d2180263c8a684c0131c0533d600990308a83004c2a04ce5802650d2583c013160d1c26009870899c7004c88a48558026215266bc0132275331e0098cf4998b004ca844cbf8026541a659c013213532c6009903c995f004c9324cad8026434a653c0131f19) (ReplayFast.packedGroup 6 0x19643e087790f721d3c868920d0b56360c4958a3f1476291c88381812a291fee48f896527f625820f5c1d30076007c19090ef0caa43440f59015056a21ec29986390cb21efc34c87b90f2a1fec75a8d33148d007e31c86590f721d3c00f887f1682428a00fc6390cb21f043bc87b90efe434400f887b9a320b2c918847f12b1007e467852d23660c1487787fb147e28ec49f801f14791fee91482cb12b210444ad403b83a605e43fd86391c76195c3dc85a70caa360c51d8a39007621ec1828295267e062c6489015056a46544d34d839c7618e414b8d4d92ae21ec8c547fb8b4e0c84aba945d1fba53ac08f8bfb1d0a045c72e8ed31966398c70282110ff52d065a0925c90ff1d3c8e4852d04023f8c51f4201852e0b2c37a920d081225620bcc1d30c7205e443f8e3b0cae1ee43a790a31a9a08048e44d4d8c72497471d941696931ee45a0c77f054a45ba43fc6390caa0ad443f8b491a9a346243fd0d50c72195c6c587b90f821d943bc887f16820a5c4958a3f147628f40c089149a9b0a5c94a8b418a5a1dfc37a91b3080e464a0bcc1d30c7204240bc8e3b0cae1ee43a791c9224e080610089578596255a0bccb4102f205147694b4183a62d245a08d19947e11fc51d4b49972e11fc5be4b418c7214b48f38f4091130a7411e82c52a6e4b220bcc1d30c72195432b87b90efe4724296916f0a9a0c1487782b523ce38944958a3f147628f40bc908090f71d3c2048f791db61bd23aec9a727f6290a267c1dd097e066404e909323724de20e9c1d3099e16d63168ec48b07046c08a8d4c81b312fc0ee811d217e064c9bc9113064e0364a6e44cf83a612fc0ee86390cb21ee43bf8765099e160c2da81932226195499045b58c7219643dc874f0efe042484d8d1b23660c4c5aa458383a618e432c87b90efe1d942678b6d0c7219643dc877f22de1d3c6c18a38899f12fc0ee9093023a4354203819326f2055c18291b317160fd45ad41d383a638ec31c86570f721d3c68c84cf16d62dec5a293b316b1133e31c81d31c76195c3dc874f1a321efc34c87c10ef2160c26785b5021205cc3ae8b4116aa311c9d081c329ed1d7631c86570f6e1d5c3df87890f721d3c3e0865508123de4182887b0eba4ecc1558b6516ba0dbc1fd8b61056a3b2a43dc6390cae1f043bc87bf0d3221ec51a933f052e32d45a445b5a20e53847d744cf96ce2d4c59f8889111a05cc1ed8c471cbe061426784cb16d212ec9a88b7318de16d42fb4d198b06074c71d8d1916d62dec20486390cae1ee43a78f79060a28fc14b85ab196a46945cc4d198b06074c8f086391c76195c3e087790f721d3c2d58d192032225451d8297219651442198cb5060a46945bf50198b5618e432b87b90e9e3de42048305234a406414b9265196a2d7280cc6390cae1f043bc8173102a406426390cb147949962d591a50c72195c3e08779052e48a465a85291156481c8658baf003e2e3268cc7c10ef21ee43b28b67111e432c5b484c71a31478631c8e3b0cae1ee43a78109023604546a691071f5e225451d83051966157c75e4d4d8b56223c6598d4c8b07074c2c186391c762dac5cb88a116b13f8e51c91071475160e7f181d31c7618e432b87c10ef21ee43b291e1114a2df45ad90cb0b05478631c86570f821de43dc874f0efe14b48b79127054a48a41008b67111e10448658b68a147449c5204fe3821218e40e98e3b0cae1ee43a7877f213647848b742018cae1ee43a788a11a362d520e9c63903a62c4c1009294945b1064a5986d887b3428c100ce5b060a536c3bf8765236628b20e9c4c1023a18e48b986570f721edc3b28715212643549bc8305268e28b41ec9351064e23fc0e98209147e0a5c10043d98c72195c3dc8765023a43549bc8305268e28b41ec8b96945b3a6c43fcb5b172e2df42c1d17f17150f6632a83d90b06060c0e9458387b218e432b87c10ef21ee43b2811d0b0649945be8bab1fc62d6a2c1cb41167a2d4426690d50e0e2d0a1ecc4c1145a4d440e9c6390cae1f043bc87bf0d321ee439b817310f6074c4438b5511062d841d3c3d907ca1c742f985f70a2a133c2da41d38982047431c8c47278a070c0cc808f07560e9c182838523b602dc51e8407172248a42c181d290f721ec43f8b4d167a4f14a8a8c6f11d617dc0d18d6d0b6b16d47e54a2d8c72195c3e0877909820474109926516fa56945d383e50e3a14540c284c503862e2c0cc80b7145a33ea932c6390cae1ee43bf852d2662519418291db080e48a451b5029858e43848148a32a4bf0c4c43e5233a3620c148d991f492bb0b24985420fa6122572100c8ff0c4e080411e820f259e0afa907c6590f7214b499886f5060a483a915c23d17c1489e92d8a1aa42b0b1c4d25203a4062a0a907c40721ed48265b988a116c1480e4508a70a4030b2448e51fd9d26327c30151f99b523b240168e38a3ef084452151f5858e484a8f4ca7b114229a222ec45d14ed479e1659214a3c3360c893ca3b146e55ac51c4d83840a0a944e88d1b13a51d4e1c28d830ea53ede16482c71251097e2d891271f6e4d9c12f85f2a3bf2d4c1c28b68a3ab0f94abb51cf897e2be227bd46521a113d627b84f4a393497452042ab881218e415551ada19a0b1c89d8a4ea337026c060445da62a2992155c533196a0cdc2b782ab08b9463651d918b8596)) (q (ReplayFast.packedGroup 6 0x83c0d4c5b103524ee2107ca471722099c5d74201972a2ef49de8bb28393007c02284bf03ba455c0ac863903922d6c51b888711062d4c5b28659266214b414b9257204e1ee43df87b70dea2cf434c8f39085a546c12f92088393011425f81dd02b2007c31c81c9065208045b68ef3168e0c3429084d927a222fc5c54201a662079e18786a2839312fc0ee91570c72546c0c08bab174e19642d887bf247a1a640d4c4c52521060689694f507690566022801f23620c147cb94530392472206cca9104b101160d481eb003e434402282c9058e25743ef8489090a221490680d91272430c08b8da881b318e432c87b90f2a1dfc3ec85490a5a4cc48b7830b062a0c2414d4045835243440f5801f0c7219541078489090a23b490684172b6e01148e490c30642402c1008109022e405415a85330cb21ee4386879503020e142c48d9b0b5a49c4327868127a23b22022c1a903d6083c242920d0c7219643dc9331060a43bc86883090efe45bc02291e70f2a1d94495880f147a0e1406c841502b20fd20d4c63903d6007c7cb81e70cb21ee43ca87650caa0b1c87d8405035216ac08f900b1eaa14cc22284851532102c1c2939b0dea4c342c744458a66209453c8385233a16246cd90310b5a3444543440594c6121453441a98c7219643dc877f00261214a7a909c80270b1c31c86590f721e5440f90cd0a5a4cc47a080450612004c0d48a78802730d40098a8683cf07ac00f8f970caa4e3c31c84050cb2047c8058f970caa4e3c3db81cf090a28fc0f38b98839f1ee43ca8f97111e160c8ef8b6f233a366c5b981cf16ed101631c95510cb214b43dc877f076a12145528b58876b28e492b89d0861718e48778305058e4cc4909429b926a06a61c2829b01b1010e2058f931fda4e6c1c28497008603cc0d4931881db308407642678a66102c93042018972533a0f3c53324c2102c5c441cf8b5633cc7b0864f287a073c10582090c5a283c5fa80c1183a026c29c93d503220af412a41cfa082283c90f80c0830328f444d92cd1966157a08fc5ab28d90366845945920fa099c0f3401f876a07ac08f801f030203640e782c9241a11ec49941cf8b6a060206cc0d9039e0b2447684811265073e19093f121ee43bc31384048303074c0c08db11d36073a0c0c48909022a2a08fc01f023e06041638201151a11ec53e42018c7219643dc877f0a5a080423d8aa514c9080631c852d1e824cc402286590f721e5484587b71e721d941008a770902293c0e981dd097e546c54193bf27ea148426284dd14c61c1c53c41d3a09629dc23f8a7a8303047c00f8181058e0c2a0c0c3b5023e06040e986390cb21ee43a78a7d151a0e9e32a8d1b021241aa0c0c3b503a6047c31c801f0cb21ee432a845d074e41ac084951b0c724d1c296920322a63cec32c87bf0d321ee43ca874f1a36298c5438d33118e060453f43a78c7219643dc877f268e44ecac341d3823e007c0e983b50617484c31c86590f721e5429693471e7e422c02282018c7219643dc874f0f6e0b2490687d9040224ca0e9c1d3023e0ed45468a7d154e18e432c87b90e9e346c08488390f821de43b290cb2149074e0b9811f0c72007c32c87b90f2a1d3c3db852d268e3cfc8458045058e11740e9920323d20e9c1ef8a6310360806204830b1a361b2434941d3823e18e400f86590f7205cc163845d1e7e4d1c0228795211614b43db87650e9e47a40e9840911420c2c68d869310361b220e9c5a90caa298c15a8ca923ca45fc53c411f803e08040e9844523ea007c10081d3097a18e432c87b90efe1edc08f9330888b195428a41d383a618e432c87b90eca04742608445060a4cc416390d321624272100c4f70402007c32a91f50a2b047483544f7840212f431c86590f721dfc3db9347023f047c182829521ee1114877840588360aae08e94d5111236b2100c201003e0aac1da8aa7151a484431c86590f721d9485843b5858e007a155c2c7055624fc164895d123a1a341ef90d0874f10147e842ab8c7250a49a342018c5e3c8c00f81eb2b4a074a0f5c655292d074e16381cf8592257423f8932803f074c00f8655056a3b4c906847b231900ee3fd82cb0eba291a00fc03b003e07262d584bd2191060616c925482f351441da403b8076074c8e486390cb21ee43a7852d02f2449c31c8b490cb105e63a78639040228ec68d8a388077007c0e9803a823f14b42a68fdb0d2500ee31c84bd007611141829331239100ee31c84bd023e4724998920f060a0a5c877843d102a222447f401f803e2c4c0e986390cae1ee43e0874f0ef200ec0bc81cf039224ac51f8a3b146a28e4523910707ca060428a41cf8c5a18e458986570f7e1a643c481c9147e28ec51a8a47039e0f9438e85350be6061481f84c50b5a28f45258cfb083219347b2921d0d11072631c8b130cae1edc38a82971aca2c4c32b87c10ef21efc34c88ed059648c44ac87e5074e259201dcb130076072431c86570f6e1d5c3df87890f721d3c0f58a3b146a28e47bd82ab060a4cfc52141eb8c720a5c2d386571a9a1ee20e4c03b0c722c4c32b81eb147e28ec49587c10ef21ee43b281c9147a12e49a841eb8c722c4c32b87c10ef22c4c47682cb246225644aa83db1cbe0614262943b12b500ee31c8b130cae1ee43bf88ed09ee233a00fc1d30076007c0f58e3b0c72) (q (ReplayFast.packedGroup 6 0x1a8c60c4825904a00c2488cd351ae23472487c313225522fe30e8732916b0c1487b45438b3616742a18392809f45340278fde91670df42028212915f2c1c2cd482585322092456c3d32b3d1a7e6b684d10d3d17162e2853d275122861a0846c913716b48d54883857e54dc16e487fa1d23d8c2cc487ba26e35fc2ff45918a8a164242cced10a0516463f18591011610b241cc0bf25bd108621093008607187c30e83028d9303942004595815602b42f545918bc61f8c2ca859101621b22417c63f0ce654943e7465797aa4fe49fe45f78cae17da396c72d105e3bdc1af8eec905f0d941ad8f04904b0e44181481f987a16c461f4817a9fe094a407c80f102e30da40dc34108d5205e1868311181d203e18783111805132e79584ca8ff712dc97947df98122bf41688b548fb70ab459b47c98c9e176ca0d47a98c42189c0e088b48ebb102c9f746c98a8610b47b485ea8d4f16bc64146a3862630f232bcc4318d2131c62b45f7988631da2f3caf7206e31c42638c5e8b1f3d8c3c945838b624b6a196d1b105e20cb22b5c34b189109be13791d08abf0f6450845158f2640841b34405880a307a289c53d05bf498c16f80308a23345c6898d9289ef14f4774436786ce13dc1b483651a0d13de67b836b1ded136626c83db07ca27ba26cca0307ba27b2267c31121550d9e77d8f1906ce342a265cbf9179a0f7c5f7400b9dc655bc0054493999a0ab466f44819d9e3ae41d18d5088f718942cd42078d4e081a22ed5630b3511162168f532ac6150c7b4442d8b36167404687e2882b467c8b74405905e328a1d3c3c50a410dbe1b783a687b327c41c28a00877f1dbc3a643b587b630621d3cc4d18f61354631436f988a3174631430b8f5217da184c2730bcd099e1ee8266853756446374267861a0cdc2894261823a133a12fc419145a0bcc259418184262982022cb5906262daa009c0132272060402280130b6a097a0c0c013008a098412f915321c2099c8e78181058e40a45108313143d06065698ae70c660602133c2670f7219649b682c726fd099e870877f0e9e099c1638a21074e288a133cad329ea2b52130c013008a097c32a820f9f2e1452022c045002607ac107904f090a0b1c56a420f95b60b1c5134045841e004c022825f9f6e489a022c01302e63a6c7cb84c1023a2bac9a8865d04be1efc3e0885910ba2b6c5698ad715c61a643bc8044841f004c1078fb7041e004c13090e1058e288451381c5143d098610780131f2e0474ad2825f858e097c5118a27143e28bc48883df030a289212fc3e7058e288c5138a3308fe13343e4420f80262b4c56e8a1b24b62b6c0e28ad51f2e2b5c9b6847f07b24d1c1878ad0840312dc2b541cb883e193c1df40438c1a10da009c0430026258a0acc4bb02d2243a021c04300263e82021c013039612fc0ac88b315f22ee47cb8b7100862ed431c82010b5604c432c82970f721efc3db874f0d323ce4a238b8f08161a4c294820f090e2d2c8058bad26b23c44941420fa55a3fb2100c01302b23e5c5b88b5f174a0c4c0098639026219643dc877f039f22bc40b41cb8026010c5da81591f2e2dc45cd84850c72195c3df869902e622b445887c10ef22d7c0e4c3df18de545447585f71ada09840d18fca82b3004c5c08159173616d40098b5f170205645cd86390caa2e9428a8b71035311ec45041598026010c5da88b1115a05cc31c847f0cae1efc3e086990ef22d7c022d51507be23ac63781a30bee132c1308fca8087004c31c85a900863e5c5b880452902546c5af8ba51696121c4504045802619540218f9716e22e6c2429496808716a40098b8100865204a8d8e1b174a2dc45f18b5f0c722282021c01316be004c32a8b9b0b5222c4456817300862ee4ad28b71038a2e941b78bad13ba0ad49299194808718e423f86570f821de43db8f39099a3f847758f810a220b5c16a8d6d07c23f2201dc08b010e095a00fc5330b7a4a1a009c0130c7200ec32c87b71e721efc34c87b90f2a007c022804302b20b2416390d1127e4efc93887bd0c9e16b43ed918f126a23b41c2900b233a40520acc0450b6a004a021c0130b5618e401d86590f721d943a7801f008a1954a408159056a3d7c90682c9058e43443ef8935070a010c8fc84871109004e31c803b0cb21ee4022801f0396073c00f8045007618e432c87b9039606a425f915315f2004c16386390cb21edc79c81c914ea4efc53841c98c7219643db8f390f721dfca7a81c9277e2ada009c2c70026298a0e5c77f1f2e48ca0d4c03b008a007c0d481cb039f483486886390cb21ee43bf94f523e9072e31c86590f6e3ce43dc877f03ba12fc8a9951b15f214842628fcd235a072460891b5179d072631c86590f721dfca7a9406835316a47af804482b3419c26c929a807706a40ac801f241a43440e491c9007623b424381ea8077402c80a81cb0c7219643df87890075072e2d58655056a494c8ca8efc8393483431c81ca8353011425f8159003e18e40e481cf26a2196425f81dd22ae1ee43a79447040206a45b28b77172a1ec45a8420196e62d345b087b1172106a63db8f390f7e1a640d441cf897e07748ab86392a36402c32c87b90f6e073c3ca8f39146e2d945b08b5d288e46749dc829716ae124c65a41cfaa3612fc0ee91570f721efc3db87950d323ce4a2381cf0402) (ReplayFast.packedGroup 6 0x14d43249357106202fc13e834d25190c263d683089c4b24c46314dbd8416331221cc20b041200c212ece6d089e36f2112d52d1841036e06d8438842f079412e8225042d09b6334825704b209b46cc4c679cae4692500cc6716460844500493787e224da6e7d1d720b617fa6e2c36720b61012695c2cb12a1327664e92829a2b42d43129564928714b41fa89430ecd3436187918f232e155230dc16923ca186c1624cef86264a12234c417063e0c9c6954465858e2b92231c46308d23d9a230c46508c23d9a608c7b90f6e1d9479c83e087771b2c3938457077654ec65d442988523d9a580cc1116020b445ad4cd78176335a02ecdcf00b9335e05482928a47391474b822b19dd0bee17d8dc50a452d3e93c80eb169d1eb605f87ac994f17ec6534bb19ca634341138e7c969f02fcabd4811a9c60b021c9d0770725039e07382928b2f165c2f6460b8c162042488c08b0b0e245a291c3cf0a451e9e5a78b75173e2ec45c28cd7177d1c7e488871f06b6345206cc7a701b1382e2d5853b0412158247fc623247e23fa702cf471c5537062648f9d1f2536c626390249b3712f42934d8b897a0fba6c1c53708b92106420945b0ab535c62879101250532262db8c88888b533422249378b4224da6b6cc6f16a5355e3d2913c9a9b0c445314d35a4924812699d58321e5338e2048479265527d64fa8eea8c831024320918299af120c31d8337099a3e2264ecfc3240930ce9898aae95832ec41638ac085a70b4c5ba4bf997760b1c5654b37955e446c54244cb98360c4c61f43618a920d841898ce2876b132c63c83b517f118ce319908894b749ac0984997885a167c1e68cd6932708fc3fa46098c12440a4c8c23d2729263672d94db21260c6c3118c6293130c441878b52930f1e2c3e68c9c9303059416248ad915a16623fac4bb02ce1fd24bfc165022a064a4becf97024925a64988a5a929f08140984937960e17fa498c02f24a1244e2ed946283931f043bc87bf0d321ee439b908d03911f666a085691aad1a7e76e85691cc91a3e16582c71289198e50d82c912511766a1b861b1105175612088828a63090c5f0452f8a7a1754910834703f24ae227bc2d50be50f868348c33234104962a490d1024a0b1c0928013071f0b241c74125824a0b2c00983e11a26080c52592670faa290a1f0c1251a26080c009866d05963f9c9338a430f721efc3bf8699163a056c120855524ea16b42ec8305062631bc441920d147e189c87b42d7838a29fa16ac5ad02b504960928d130406004c4b492670faa2582092c6331a26080c0928fe71e821ee4306852d0efe1c343b28131129e155496681cf060a04244bf80b72182198c4c9898d132e06141ce91a0824b344c10192670c663f9c7a087b90f7e1edc294860d0c1e1dfc38686991e7215541828313024a0a9c08482d5016e198c860866d1fce1ee43b282d72aca42441c185ad23424d3c4c343158706468216bc9911312509cab242d58a5225f42d2824121222c748be85ad13020b342fa82bf050207d43dd412584063f9c3dc877f0aaa0c4c18a83050f821de43198f410a6214bc306926712521f743ec893b126234cc49b84f7126611fc48984cd1f062cdc34f82d705aa0f84092868e89ef13dc86081f5208934ce1898c551261344e6898c0923ea302468991c89a3713546ca41a98c6e06a25a8c21316a134661898436979f084c5e74d139a26434268bc5b72b51344e00985a5198209046348281241a0c4c46e901524424b9458e92710b5a4d6c93a4d0b892211ca67bc2cd28c522be2d080bb04ee22ba0f6c4c503d9338e1878bd6993b4a0c2268c9c996b14ac96e4ca3897a1482210c62b0841097e25c825e800708a40014c83888e3eb263dd5730cbd31c60578e0a8feb310c3fa40038762000a377c63d2b71141e2628506865f0904377832e98d309048a68b95009e005c00d80b718c6189497490b498c755949718392839f1dfc0e74c5d840a4cf262ac62f18a9315e16685ad28c531562d290f898a716dc8c7438b8912397c1ed830f28ca132426683a507160db20e7c313039d31361898554988b122472f445988b23902621c089011a12c242cc3c510b12fce5f98ed880b7027402d4095819602521d3c3a70a4d30e68c793e3186716b4a7d4575882e15d21a5c2df0062189c1a5847498470c9418e8c04983f39541128e7e981f2fac90b4c099bde004a5f7c3c720052f8e1088c3897ab4a6ca874bbd8b5648925c9c42317252e568a680531fbd2e4e327948525cd2dae0dd80c0969b194465741d983b207845834b4988e63be25a3d311141e18125a0c0a927ad0dee1ae837b04252cde31b8dc09667022c04380a50162451a589c0a926e52bf64f1927895f33cdc954846e8927124c6774a6f9a5e29bc0a648bf99c645ba2f8c241117e17c22eecb63176e0e145c945479ece151a2edc5dd0bb6030257bc5af070a21ca575c5af070a0f7c43942fd870a0bf254cc5a901560a3c13b8e2a85fb467417e93fa87df0fbc29349ef93de2c3253dcc53186d27be4f78b18945b28b458c8641166528b6321864518a9280e2d18d23043d27be23b8b2893db11dc58641fd843e07e40fe873281af035c50289ff08ee27da4adc4b709ba147a49fc13502991b261bb837d07821b2249ccc330626302a407cc2321e91fe640787f88d47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc10889ba85ff16cc550857b0dae04c429b956525c642442d686ff159a4bac17f84730c4248f426284d508d62a4a37fc57b0dae04c46f789bb041214dc2d186550faa2afc7528a2f0dbf084415a8e6283db15ec29b85a30b662a840f68a83155a40c429d8fa48daf16040094637896e43922d9c57b0c5a16ac8f292748b1314dcab28209041654141c880308af715ec55f9087156e15ec55f852b03da2a0c3dc877f154a29c22bdcab7148e07b45418a2f238e004c3ea865914e2169456687b90f6e0c4c168877f1e721534120917c8a77102c608438b8b5a4f920f6d27503da01ac55b41ed83da3e5c54941eda85214ec556847f0dae1f043bc87bf0e6a1ee439b877f0c6e29c446e857b157e263452e838b188a07b4566457ba66204c229dc4bd0c5e42b40094515a4a60752288cf4b0af5141e4c7833712dd0a0e72c828288471b7c505439b813a09521b9cc21141e437a199c4bb0a2103562d782870b65023e1998065011e169c9d394c70a760e6c06a433398123e44a43408f9f2230241b98def00ca062c8f191ed0b560c141928bc30a5214d45608e890846023c2838817158a0ccc15a95388667284450a89f107b216bc19985888a0f023c11982471c82284450a89f127021e6c3a183a907560e0c1ec83df20ce2812211c5ab031647b429a8e89181214a46f791f304ae0a0411980d5142a284456085af1d32162a06ad58d2a71019603280d506e7022c04385ab04ad035603280770b56158c2ae837120aa32ca032cf9100ca21ac06a8373016202cca8185ed22b20e7604682b500263b2447e8917070a235a1bac50713f64e4206ac39d0b4e035402584231966481c1ba85fe88470e742d385ff1e96544c903439d873a1564a8c8372873b0dcc01395131c6d0dce06a804b19663aea0e5c2b501df503c56040d18c6a034206ac62d1f22019443580d50aae1564077837306e22e4c097846d039622b42f182b5281d0dce1b88b931582004c097846d115a072e7ae866a828739dc78f85691e0903be31680d506e2155c5c9837500ca21ac7c8812f08da54142ac801315820ad40328e63104235e476b40d586ae33e4ac6812f0026035490392231b3a0dcc0a180ef088e3b4c7678dcd1c5214340cf86fe82870dcc2d380251a110356ac68cf9002601e4097802d005600942ba84231f22111c28a864f039611bc4618f7309ea0dcc12d8ed31d9e3ae476483af073a03540a18d8d0862300a06acdcd01aa053a28acf9100ca21acac68cf90026145237fc7610251035607c8e291c0e03548a146df8b6e16c45044515942e145236ac9f917c62c3a35fc2c7136105fe6c98e2d02fe355233fd1710f65199e1e9867f2971144e5f5862888af0d641d88cbb08ae1b54398903882070be41e48f651ede040c655941d02e1040e17c83c91ede43a47b2808d0056005c082810308de144caaa4093901a3db4403400da05a1abc36380cb08623fd400680928b1f119c7b2457ba1be3d5ca63428388e611aa0e9c1d3166d074636f828303a10ce639386cb0672003409443a3a2ba25a2049c3a3012515de69186fe8a2b178c76b451182d2363a247c5770af60f4489f445d8b4a09643e3809d13250c2659083091c8111361658926886f533471543bb9b52060a1d9c23904a90cee2d288a90482189422e40438aa61d54021424d8c7a16c49a2415d9e8a534c80f83291c92473486a40d18c8618ec59d40959ce63a841148d02806f0344292851f006e12fc04a8d13264a21140ae80590a290576292851f097e025401b8d13264a0d9a068c51f006e12fc4764095812a057406841d98b1e0d9a0aec51f0cd23fdc303865f23f61884090c2451105034628f84bf25c1025628f84bf012a4b8401b88450652147c25b84bf0cd2149480d8ff7104e181c32f866523f63e44310813f029221ec1b3803b1f2a54d40ec814505ba1d1402e8883048e04840688b0112da1442068cf9501a20574490810d13cd05761638ad102f22202090d26f14c103462888d6b0cce293202ec05d1ba1025628f866921b6211401b851f096e12fc33493a70b5a181c6f793a30aba0c14a8f8f630a524abc3c98c2d14be2f344b78bdb17d22fdc0868753086d00de04a80370a4a048419a837f02923b5204ac52502420cd435f837e806f147c25b809520e2149425f80371a260344090c5250a3e12fc04a8a912a6a00dc334803b04b2283c1e8833b06fd03461ab8505066a1134247875f0e4e0eec3f7837f0292372204ac5252a6a147c25f80370cd20ddc0f083d10076283c06082791c0900f600a80250fe2235c42988e10242043428840378a3e12dc0ae90712a6a14940ae8e5f1b3e147c25f88450a0a09341398357006e0dfc0a481431cd900de1ab85ef07a20dc461880c1004a36ac01e8d1d1aba358c6b38cb9075e00da01ec03d012a369c70987af1a0d025604a8f131e2a34041d980d0807b00d401e8cc29cdb3b3c89a8ec9012a35420aece5f1b3e147c1268273096e14941bb838107a211cc0a481431862363476a8e071d9e3b246a8815d1d71397e28f86691ff90ece1d983b91e1d00de01b80d08f6b13343da8eea9b870f146e14db1882236c272bc0832091395624884f8982705dc6a8456b982630649418c1a85bf00a42b582de9ca7070455e4e458822135482b48318c7e0abca498f9e84fb) (ReplayFast.packedGroup 6 0x16e4144800892b700ac00b8f87195d254612c804b153d176e14b85da925f528c5c34927858e29f2103c2c71c7501c610380709243445415f4595851e174c3004437858e019a087c537021e360c2ca8436922f543494d84bb27a123f633493228daf05a436b48e197522ae246bc47713e92356143932891931dbc6d043e193a23f9c3dc87b70efe1d9479c85a51472483424f83330a5218341f08b68918b11dca1748c3890e42ba457c4c10832458c850816905e6363c9da4637aa0618da456cc67244917f62fe8b4e910302c44574037806e4ce2074c0e9163503ee07d8daa883b168420e486b962a28b2419c2ff15950d2e328834a9057310c5f945918a7a1642413c52b06261bf216fc5350c5a16ac0c584e505be2d32410d4c91bb11ffe14e87ba8bb309042ec47f1870a30a47f292688fdf063460647d9964a31dc1688b988f6709143008bef0c0d0fe641c931129aa0fe23d7c2c717311e9629b95652a0a21523a4cc7516511c1e299916a8b27084473d457d8d321d043c191af061e14a461c4067936615f409882e5155a019c55885b1147e0a1c2fa8a270f3e3ce49df40678b26019c55486358c9a197a2c9c57d00262aba2beca3f12ba29a452c941325462a9c1898067155214f41728aad147e4244ab285ad070626cc14385f51b2e1e841018737284a3f7a1c5d3bf258a0b5409843258f4a4b12172c06715522c740338aa9147e20cc09882e514aa0c94557838b282643ec894895d0b262a9a192c06720362aa2172c0671552406c4198067155222e4558813105ca2a9c2968aaf1fce486c3dc82030efe29a45528d132b4a504a172c0671552062c172906d15150b960338aa90b525154a09933f060a20cc45c8ab11056406c55740678aca28fc0338ab105ca2abc9c987b71e72289c9628fcd0b5a131400985a504824f94a319091154e20e431181252142150a172c067156228fc31a8aad05ca15f451342e58fa21a6431a8aad00ce2ac4172870714a90b9651f8067156218d455687492826289c3d78aa70fa21a642db85651066062c3d98325063a2f0c2fa895d05ca308c0b28beb107240344088e3c8f6733e44d9840502611ebe3e6877f2b2a29a23a4c067156218d45568a3f144e15f43e7877b0e92295463d8aa71a2e26ca3a4c7d10d321c1e6298a688c6b019c5588a3f0cbe26cc310861d144e10140fec1312a5a1752033d1fb00ce2ab45578565002607f4383438b947e56944ae4067a3f62abc3a48aa70c6a28fc4d9828700ce526c1c581308e9347ec55788dd210e499c18287b904061dfc5348d132b2a396ca094707944e1b7c4d94705a3fa398a1d9c28f076518de2c48dee8b97282c21185ca8bb708142aa9177054d164e65681828a3f0acc38a877c89bb48143bf87a10efa3ce42db92372b3a4a0c2be88c50be90806102877f221106de83081b683c31f646b441b7840206dc0f0851f036e45b42e88ce483c3164c26e84b703c21c1228fc1b70b26137425b868503c3187c6ea41b78c6e45b426e84b7036e46fc342868720a6187c2d684ad19960e0c88981b103c2176c497895b0a3e0f540098ac1248e004c89c8b39224621ca28fd1bf056906de0f0916d09ba12dc0db8d210a3d06de0d982d90e0a187c8b681b7018113a655184e9152901a60348aca8d77176c42144e989d229ca348cd870b31180e29b94ea8be716dc65a93bb0be517b6189852b240a568c3bf898681bb533406e451bab52441490244e98e0e04c2270c1f91f7a094a012c62d0b4e4bd401244058b7a007c46a92c487f335dc30040a5934226541c28978804b169c20284e50c3a197c2028025014a006c28d8521097a0fe427493a3212a1382274c20b08091396a60855c880b02942d380250a36148425e84bf07f210142ad84e50b4e10142ad80250a36148425e80a51eee209c25f8f910cbe1d2431094dd25521aec16044e58e92138615a8154880b146c05283f9004a148425f84bd0b4e2f7c29c85351b9e155c20288ec87f30294012851b0b4e18b41fc855d2746189430e804d194641721fcc0a50b4e3d5c025860707f201ea195c9a1131e25044ca89792a162542113ce07182638a2052c0250a364bfa01ecd3f1a82089c65c4025807a00942d3832b014a139c50786010c0e0fe4647432b8f5e169c05e81bb038213a419587f118ca30ac9d3432b8c5a169c7a78606814b510c7e3892c807b009427084e50b4e283c01e83f90c0d00f627084e5141e53642d3862d018238ac33582790a2e180a012c7ef0f5e4f4426285a70c5a009c00a80250052021c05287b31f22138c2f6807b03063d7c7a7832b267e00f48ec923d06ba23222f6c7af0b4e259c1f980650d2217b23d9c7b3016602bca8885028f67169c3d947f18a2e51fa3f7c62d0b4e3d3c2d693328f6718b464c866a8a37169c31687b30a36146430385f90bfd1ece2d387b30b4e18b47a847b3806e17fa2b0c5390ac117b605880b30bd91ebe3d785a70a6e156c9a884b7291255923d7c5370b4e18b43d787b312ce481c05c90708f671ebc29b85a70ab63d7c81d47af9bde169c29b82450b3d1d8628c80368ebf3a7c7378dd71c5e3b746528cfe8ea74c5c46a8f168e8b004c970473189761c9ea768ca08dff05a42d894e928b208cc1c186d78ffe0b122ebc15b026116ce2eb815a8193031c0648e1e8af7)) (q (ReplayFast.packedGroup 6 0x8044f5409189122bec79a87bf0d32004c5ff8b1d18020f9427b403f807e01140d480130a92084c0108461163a2f5a01fc045024a05cc244817d061e0f6c32e88dd05ae1ee43df87c1088e1dfc39b87350ef244bc2aa83a507560db462383b9018e00fc0488729067d01160d480130caa4e3c02281ed16a62b5459f81e70b4a18e41ed88dd0cb62dbc3dc87bf0e6e15f41d2889716e507b60e28b3d131242ba022c1a90caa4e3c02290af282506a60f683a307d238ec236936f0f7214ec3b28013024a06a4199838b16ad06a63b28013024a06a4199838b16d114ee1f4846d07462d640d49412871742041c58f3088db07b41d18013024a11b41998b7888db07b41d18b5509220fa471d8b6702f21a6c9b743e9824a0f864c6801287470494009898d03da0b5e1638013024a019c16b8a650666299c8408feb0717055c1c18d1485af0b1c9bf86590f6e3ce40098125038a29dc510833312062a1c3ea85f108d907b600983a307d20f844be846105ae171429d8fe70f6e0b1c79c854503da0e2c5104545838a019a29dc2c700ce0714543446191ba0c4ca249413210e1edc79c8013024a0b1c51082c705a230a41998a7885af25f41f083e9086e0b1c16b43e1824a3e5c1f483a307c22e840e28b7687c3004c23083e1282511861f481c51fce1ee40e7806687d30e8c009812507d22d945ac802716a612147d285a506662d5c264853b0c4a3eaa1f4c1251f2e10dc1d1835708c2512c0928013034e2bec168923509920ccc5fe41a7802604942428fa50f721edc3e087651e721de42a28b0310c2218c1998aff099241a48aa8ddf21ae4f0495885c3034e0fa222ed00f08b915162428fa50f6e3ce4092801305a230a4163833314cd117625d845d1de21fd2230c01307460b1c53a8fe70f6e3ce41638a1f05aa4b121d1c0130746009c23080670a8a0b1c022454591ba1eba230c013004e0e8c230801308c615140e2801316122dcc5b783df24ce425c7e845458026118c163846d80261954625883307be07147e891dd14fd1186009846108c6049432a83a308da312c4198a6d0cb2499c3df82030d3230d41208cc1050217d42d687ad0a8511b6236852f858e2b4a236c02700260e8c09286390cb21ee43a782c716a62d7461a8b5729324c9a231c7cb0be111862d280128747169429740b7915e02da133cab7151a29f41338a6a86e30b243ee43478116023405880b31a6d0a0e25e90e505050d0e073820c865f0bc49a042839f2e04ca11fc23f0b4a417c317864f082e08fc6348f67050612e448d8bc71dc10a0e11f82410b4a193c3e4832f0a860b6c3e28af905063452155cd4b04a508fe8fd81f780263e5c97041f59ff20962099d2e1025f049446741179012465443a40db828e0e02027c2b515821e744f891951609009e0138f971f221d12013c41701b643bc86095b71f2e039c0138603041a013a073c02f01cd009e06d84172b6e4164013857501b646c41a090c1082e56dc82c80271b6a1b249e94027804e540c4b440e78b4a151407340db81b61694317866b1f2e036c18d8321082e56dc25c8b95020f169410681f701cf08fc2cd40db81b60c6c20b95b72456036c18d841701ce4dd46d140e7820e0c6c19080e71e3645ec59940e7820e036c18d8321082e3e5c3178669087600ec4b6812f200a256c073864b1c4e4c82073c12f0076105cadb8f97102e2f4c11c813314de3e4412c9321141e039a083c0db06360c8420b95b722822f8206dc321082e56dc31780db0c9e1b447cb80db23f625e2077cc0f0061036e18d80db1e9a03bc0838f9703ea022c08b41f59e9a0c6c7cb8dad047a045ea30945720a1041e20b95b71f2e42dc334803b102e0aec15b823d296a00c2077c0db1e9a0c6c19084172b6e3e5c31780ef0ca24014ad68f67025e2bd47b484ff22e2222410640ef864203bc86a84172b6e3e5c1068e610e2103be083914b01b63ee408b813908da199c00980ee822f0c8420b80db022e18bc1d18621020e3e5c1bf81f508da3d0c0a941f58642105cadb820d063618bc2318f290555041e06d841703ea04ec7ff810683eb3d3418d8321082e56dc7cb917121aa07d423692a922b6324a0fac83909fd041e18d83210c5e105c2a3864b0569036e18d92ed06e21fac1a3837106860c8420b95b725da0c6c317915b01b600ac0fa846103e61f8206dc4172b6e3e5c7558af51f5236b401884ff025e239c0a6810701b6335415d9174868f263c1a380b105b90d1e7cb8343131e0d1ca5c831b082e56dc5f588051f5236b40188669025e041c15d8816900b0d0c1a38321082e56dc209831b17d62d1c7cb8d1306e24bb4182862f005608f440b82c515023e446d98ac1142e04dc590880513be286450384dd1395263e1b892ed06361fae0d981c1037a33ec47382ab0299033606687ea930f4a3c10649799a264b824b6d0b7218219a4191803b006125a6334820d0075166e2cd93030b3d2576a228c8318bd1c4e6828e7504523a8a388c1f503e64ba47ba45b983f23a4c129457b879e1eaa1b3c23d057d09a60318268863315ec55f41fb844607ecacc4043840a0c4c15387110e261e0c02142898f26516c1b3426b852e190c38a876f24c20acc2b7840702460c62004c211052e190c2958205093e1df43c387150ede1bec15782b30ada368411681ab04d6) (ReplayFast.packedGroup 6 0x3634a8e8eb90d7a390c00d8017002a0064023817b001a032c1348ec1205e119ca5b914b0aea37340a78ed30aca4eac50980f117ea07747318ff504b643ec32b81e50d8608147e742698d7a011ca8e807b002e006c024817b0196363475c8e431da610c41ad9379139a293c10291e327d905ee6c68eb91aa205cc588817b027a06d47038ed31b9a05c4655849109463b241d082691d820d6c22883b684d340bc83384ee8197001c03d80491b1a547475c86bd1c8600cc00d8015003200340658ec1069a119ca5b85751b9a3b4c9d58a1300c203c42188ff512f6398c4b586c303ca0c1c34540cbaa3a3ae435e8ed306b61994689896e801b0f3c1e28ec1001a3b3a04bc07b00923634a8e8eb9008e05cc04b8e07032203cc09e81dd1da64de46e68ff50d861b2c52284470cca2f4204bc173017e01eca8e8eb9006600540238d5101963b040068ecf01920f0476a8ec9074209a4357809684d31cac4038ed2801b547475c807b009236340238d5106b2003476940cb800e0eb475c8d5107920f441e783c31d923b54767848105da032c81686ab0e460e242c382bb1d5e06bc13481f91cc50af63288e8c84ef07d430b41ed99be33fc2b48d0e838b19343238ac10c420ad4acd9194834f191c4d1418d958228043a484c7026f2c648ca89fe819b4424108851e81930f145b54091a8b2374c338401f803e1e2c3c487950fa2443a042c5e71e4e2b0203ec0cd019234f2003c085000e01f43dc92c31fce21e2042c00700fa1ee4843883d0faa0632040cbfb18c501f60e2807d0eca063404880070102019c1b88f97066620a41c5882c810331540c6407f8c6e4baa03ec1ed00fa0214040876520f60634465881d05960ccc3f3407d80fe0214040876503da41ec03e818d000e3024689833311e901f604882c70eca063403e88370b1204da03fc73700fe1d940d3818d01220b2419987e883db02441638822838b0b1c04841a781220b1c09b418d8026001a03fc08500fe433a0c3c4a1253504de0408085026d05f62f1810f8482043a09bc82320f620b2048c813000e004c04888a325460b2c3f24091800e217431c80130102021409286590f721d94199889920f6127444684111f2e224a003c00701221f9416588128123001c1638370800f001c4288007058e22ea003c137000d020e7568e2305c63a3a003c091000e05f40c3807f010a020c6a186c10576058c0c68f9127ed06367c884f8830f001c042807f0122356c0418d43047a090436082bb237e354c15e816302fa01f40c3950d03da06340d38c1d02360cfc0cc866f1abe0f443e18d48834f10841a492ae830f001c042807f0122356c0418d430d820aec8df8d53030e0cfc1b682e11a7106360be836f04ee069c44f82d110d9001e0be8091000e020403f8473038a09049e8931b253a0e641cb929b005a02f45638135031a34a46988d271a5a115c68f418d82fa4e140c641c582fa024465e816307520e349c293d107324a6c563818d838a0b5c0c643a985720ea49c18838875318ac1cb8393181a191ca2b438d9fbe4a8ca3191c11c490b86042807f0cde357c1e38d590a160b8444f436d812201fc04286c10106350c15d8d5302c609040be807d09fe07b46ad950d141e0cfc0c38d451a720b8c44c84c9113d07b603f80850106350c89f84ff1abe356c3378277123105f6048807d010201fc04184bb02d2431c19986c1032a349411e8239158a2fd408d838d1ed102468fd8090818f42d4120829f05860b6c35d4091818e020404280910b525694477833f06da05f446688871196429c264876b0fa63f34431417d83da05f21b6c5a90102021404192a3122e37e412490da83db0204042807f03da23cca09907b062643620f6c1ed11320b1c41641ed8102021403f90a709921da43b587410fa60ea4189888d1f9a21920bec8a3058e20da048c09102fa07b413bc081010a243448088d906da42347cb873b249e23920f6c0c7012205f404d809d03da10dc44f41ed80fa020404181a7216a169468a82410c4a0a7c727842d1bf60b0c4cb89e91bd6142c6fe41a7810a0eac465909f11a105f60408085120e22dc48c88f9214e13243b587d31f9a21c2048c0c7034e024445b88d3123205f438183db03da0b44438417d818e12ec04e807d06662b14077842502fa12ca0f6c4bb03da026c04e8081010a020c7068dfb1c1209dc10c83cb038232c2048c09d012107b67278b41202102461998219098a07b444388b1012223020f6c1ed010a020c1f488d110c618fc168924487d34234048873b24b221ba0d3c0850106227c483890d0666069c48243ab8102021403f908501221ceca6188f687471644ab242d786da0b5c45b82c710910db6040808500fe246448088f1210a423c7f7433f83da230216bc08500fe4214048873b0ec6200a0f6c2c710ad079e04d809d0666058c0b28241198216cc0738591088907160428083113e2414483890d034f16343c787d1277e21b20c6c08511a62364468909f02d2232a063c18d018d05f69768e4f05e60dda09bc1372921031e09b901c8123021403f8083218a4212022c1250026296401fc03f282606a45e280130a9223744618021163a2fb201fc03f038a00fc02281a9002615240488021179e2c740d34091807e12143cc403f835200fc5e08afb09123cd43dc809114c6))) (q (q (ReplayFast.packedGroup 6 0x1454074808284eb482c4888d10822f56349058cf30c9e3d842d5859503163f5c2728e210c5a1a148de8ac1022e0bac5078caf21be0bdc06f82b704a906ee1b28013004a16ac0dd82db04ea19f414284fa84eb004c1b281bb05b616ac2728e210aba18b42ca818b004a46f413a82850d020dbc8379179198e0dcc06f8255056e18a447f905c86df46f471085ab004a004c1b2855d037609d414282db0c0e283c8fd839c84eb09d433d84fd0bfd06ee71085ab0aba16540128fb503761a1c34285d10dba09d20ddd3750b561394710855d004a2c4c0648bd305860c74122949e819303240dd892c86db180434189e50d010d9608f91fb0e890c1e18389a686bf28c410889bc86b72f947138c311021020e4f0855f01050d6631684c3194109e613c924d0b2d0d3e2d585372a0a09048198ebb21b90d265bf82c7151d0ce6a868025098509a61638092843314dc134409386722dbc56a809304222742049cb5306722dbc0498b3f04322dcc1a48b7718a61e8c3bd871915aa190c1ee935f098a16dcabe856d0ae22d9c3078335253e0aca1a4c33f23f62dd219fc33f019a2db219fc093167e0ce45b78ad50c8619643dc877f1312481219cc21916e60ce45b68093167e406c5ba8ad50c722d4c32c87bf002616942be4339a03603345ba4093867e2dd404991fb16ee086456a8f9116ce19144e88b73111e0ce41a4901b0cbe2dbc310861d024e0b341a787d10ce2131426a8b690ff63aea1a7c21916e61e249fd88a916e10d2619c833f16ea47ec5bb8f9116ce504c77587d10d3208646b68b7286730cfc5ba91fb16ee08645b985b706710cfe04980cd86b2004a049cb6d019a2dd4009809316ee0cfc5b7853d04322dcc56a86390cb21efc34c812506660904631893123310cfe10c8b7315aa18e432c87bf0f12345c4e84093819a2dd45b68ad50c7219643db8125008a223c0db91cf147205e414b86930a56024c5b740cd819a0ce680d8b6e819b2db41ab8ad504322dcc51c89d100130a5c32182110012081493f872f019a1df422a88c8843308648fd8ad513a20d245b6833916de2dd415a80131406465210cc33f16ee504c1af84c509922da41ad8203069e2db41058a390432255a1adc35b16ea0d946048b6c86cb0d6c5ba833f00890d7e1ad8b7516ee0ce491e92350b5a33dc875435b93a20d6c5b6834986920d3a1adcb77067e504c1ad84cd1f222d9a1adc35916e218ac5bb833916de483499695bb23bd0d66951920c869f2b5419c8b6f0a560d3c5b8854f0efa1c543b78a3913a2190c7c78c57250d0d3e2d4833f008a2dd41a791fb16ed0d3e19f916f0efa3ce4a09833916de4c5c26284c9241a20045b4433f867e27421a4c20514710cfe19f8b75004a2db419c8b6f201228e219fc5a90c5651a4906433986722c745b843398b02406c0098b74826f0ad409b4307a3ee286a176d1fb056a035c7318ac10e9208444f68b1885d70a140608c8f0c0209c4341404f8026013a170c5fb01d61a0c34081c104e2370c8b384fa85af3d5ca8f8562850b174470b8fc484eb19343238ac10c9e0ad472e940f1cc619e40c68ed484d318b412092e32aca12ac1c9423ba54a3de2003c00709b908be0038fbe844f001c26b4217800e33f2008c0070021028e00380a28403001c35b41e5840a27320e8d38b28f507362d2854280870c4c10280430c1e18442a992bb1a3104de09b8ac0836339742dc41a987a6523a0d1d2ab158105ee41c9566829f21ec05f80ad19a104f69c483bf249504e6ac2830f1a9904a693989348223011c4a841038cda0282071d2d71535030e1638a9c814347eca384033a30e5032007d471001e028400985f125aa2a82007d4710066030c007927301974a8c009400fa8e2030c01982130196003c96b86590f721dfc071820324ce45bc1638b8f0faa2e32071c00f24e6454cad788c707aa3f44140801304761f1a065c03325ae06a410940c3a8e202868fd92c6812f474c67c4033a3f600ca049c7d5002500ce55189b1147a0a1c533809300ce21a47e8803307aa56ba049ca3d07be1a34242847f14f208fc544404193223012019c2c9126900361088201040a08ba002c2f9060215fa000c047001a02a405680c301ca038c0708ecf1d2a00cc0498139000e38a46e6819f00c23b4c2868d51195200040b982272592040c2488ec9075e0e7c00286e10e8e1ae490c828507d5001639c86ad070e00148d34001833e40d40e6800100821b8c75c86cf0dd6111c0944093801a00cc0708e2901ca011c6c68b11029e35446c68e9d0d621b947678ed30a1a09d40d18ed520ca163c75c83651cd900ce760800d01ca3b3c1d880e11c52038c74a80c3008e3b4c286835f139a00cc09c8dcd08a23c0c0cf833903a100ce714850d1d2a35446c68b111d3a1ac435a86e50e96028414383ec801b01eca8e80491d7236340068ed500663b0476982eb08620d6c049848b1b9a04f47144033801a3b5403d80490066005ca8e8047019605cc04b40cb9d72363476984311aa232a4065813d1b9a203436687390d8a044470381b102e2040c2488ec907420bb41dc8386819736347698d511c522c440bd4097801a01ec35e8033003600540238097069e0d345098ed31c8635442b28e63042e3a5476a80cb1c5205ee0d185092069032e5fa813d04e62f22006c07b0092) (ReplayFast.packedGroup 6 0x10d2058c0090c8e02c454280e9106603dc06b8ab881ef191c3268ac10c9e2a5429595a314e503a6058861d0c4203a409880ed915219ec84840e98c8e26f43268ac11462035452440b18c8e02c459481c5140902c632380ed01d202c4323864d1582002432786310c4201fc41a8c2d01ee31645088c1718d60f7c263830b050e2eda07bc5af0a6603dc07fc2970f021bd43cb878b233a4fec1ec40f796322c8c6d88b0481db34ac0e2844c81d302c432380e9187a000c2e393e481d302c4323864d1582002432786310c4203a44ef8b3918b60a5c20480ed192a14cc3c086f50c261e5c38b87551f1e10d4166923b057e20d41198c6d22ca3062076c6471672277c3268ac114061b7a074c0b101af193c25480028163191c0588a07038a2cba058c0b101ae191c4fb864f13fe0a5c00489f10c8e1934560852b0c62461206bc6470c9a2b04327889d185a20d44c18409245902c6323864d158214ac004864f161a2c64ad18b0480131934327864717a2074c1ab80b1184a03a456089ef01da29ec00480d681db191c32780e913de193456080ed0412087c36f80d681db16ac323864f01d227bc3268ac101ae0ad42dc919481d3193c323820703a502c6327861d0162004c01f87330b4227cca63920703fe1e92058c0ed0162193c32380e881db193c32382c703a503a60498477170902c63278647016231cc2d3864d24a60bb2058d4130c8e193c62784091652193456081d3113a2812057c4d9139902166748e9081031c0484090430309017602e83490d3e3b92032c0850b5618b46508065000612e4040408b8b56417c03240858a6e000a032c0030053540c1a740038106000c03280e90052021431280ec810b062c01291252a5253441e783d315563242014c62d004a062c01480850c4a14d464840858b56157416f8e5c8053022c00a8029016202140574065803a01947a493b71e85019607b8f91036a009407f8ded09fe078c1e7818300ca0dfa07fc0f7036a009427593b7141e078c30282df295503de0da80250352534499940e98006020c0c580250b5603a461784f901ee02bc6d48017005a0a7c562809f197e44941d98dc3125902be05780b30a0103de0128083000603a407b81170b5603fc0598104822f37cc2bc83d32a5104160018025010603a461794a90b5603fc05e892c81ff009461794a918c903de01285ab079e1404a9480af0c42189414f8da91c423b9c42040e98006020c2d58f9101d2019402382d701ee45e412a82b5079e119c16f90031bea181207bc2bd01063e442d58065008e0b5c12c8013056a1af456094ab281d03a60748f910006020c0c585ab056a54e40ea900102a60554105828f037e0b7407b937517f60eec0a840e981063e4400184c5056a054c00989cb024626f44f0939f1431023e16590348007000c2d580e9274e023c8f685391b9e4aba07bc5e501fd03a60018083004a16ac074917905be03dc05582390766041401685391b5238844109075203a060a082d1790416020c2d58beb07f22f8207bc003010603a48bc82df0b561ecc001917905be082c041818b004a16ac3168883010a189c3108625053e2fec7108da92042208423a901d01ee17940c192a9058503a6105818b0c5a0a3c12288830c4e18843128e21010a0bc42354085910618943108caf17c202bc16e4003810600942d580e90aba388404280ed020a3b9c310864900060bc41a69355205602fc090860480070ad400994d50aca4a6c2bc85ad0b9e35dc7318ed500023a5476085e703aa33b40018cfb01ae281450c87b513fd041607480850b5615740418025020a045c5fd81370f6642e415f4137856a147208bc5ab09ca15743d98be0820b021404188392972518441c802507fa4cca076c18b043e16ac2728e2103163f640fc82bf17c20bc4624408581d2388418e85ab09ca157494d8083031602140768dbd18e22a6416e40f7a5e620aa076c08501d20094a758358810b03a404285ab0aba388418e84e5010600745f58da902ca0b14124823902c20d14076408581d2388418e85ab09ca15740418085003a36a45f581650f660b12042c0e91c420c74a7585ab09ca4a6c041818b004a03dc41c946106aa41d41d982dd015e31c45f58339010903de710831d29d616ac272855d0c5a4dd45e98dbd1b522fac19c81050ca618a2074c0830b56189429a80e9057e1ecc07480f70c4a045c00982c129aa36a40b78fdd06724b8208bc0830c4a14d407480f70c3a14e43168623057e08e47d980130cbe0d4401285ab1582045c1058563060a0c9c3d38bd10592141c784411795820d4466285e7056a04dc75f884e81ef189407482c129aa187404181651b52197c0c140e9810620e431285350c3a18b49f380e8810b4c440098c91010903a629a80830c4a4c4430e85ab0c023d6c009865f0395020e0c580250b5618b42ca8ca100260d9404186230a52189430e85390a6a5354648828506da16b4074868505b644541b98a0f1b9e437c64b80df04b2095421c82bb01ee045cad291fb06560ad4146818d1cc5045e0129431098503de11f8475098603dc0c840e9a9aa18b465085ab0b2a062c01291251b960dcc50784fb21be08fc73884c304b2082c602408386ca004c2d58595004a38840dd958d1ec233cc90592b7022e09d42e68dcb26ea0dcc507851121be)) (q (ReplayFast.packedGroup 6 0x3f8487e940c839b1afc0df810328e207442028fa10b5204a40e88565036208440df810328e20b44163905f1cca20e41208a7914ce073418985ad0a35074606181cba03606fa0e4c0a1037f4b1c00981bf01c653b496385a5025251a402241c5a9da51a20dfd2a3025106ee23b86ee834716b42db81a2836b0f7401041a986220082094c129059649da0d3c2111cfd06060fc92aa80e70d5c039416184f2094a0aac81f1875054e05e80ad126d04e659885b71659047e08f85bd0b5e323209bcc7f0d4e320208fcc891909043e29a8649063e11a413e40b98992054a010c0212036548c4768021026e52440aa80b9023e1c0c0878161027206020c2c7970307102ca11418196962d0c5a29363167904e609c810e82c304dc477802082ab02e408f8703021e04dc010862b15e62ba4a488aef26c64794576411f821e04dc01088ef02aa2bb408f84c5099241fc577411f804204dc477815515da043c08f85bd00ca4fb4295863b23560e145744155821e047c01089cd026e23bc10884050ea62d0ca4884c91689047e01080b9139a01949f6813711de2bcc5f395a517b2102c44e8130821f047ca5740b9823e02e453080b9023e52b2086d2a3021d02e605c87030b6e043491b87cd11da1dfc95193ed2212425c6ab410d82c2055405c87030b6e047c2b282cd0a0a04dc1a3802104820cec454946310160b0c1398625053e0a748748ce102ae3304606885500a20b1c4128be116862b1c0864161817215944d44155817215944d480210c560b1c5a2946b11d902e603293ed139a055405c82030c7644243be876f0e2a01949f68ad12b5228d42d68cf71f1d05564e68155146a008403293ed02aa04dc315927f11da1df480e8e1523ca090479c8b45168623f49a693c082ab0b1c010806527da04dc315815500ce2934442905f23ca293c529959509921df479c8fcd14390556010862b28d6221205cc9cd0042159437982111cba0b1c0aa8f950172172473e40b9804218ac26684d505ca02e45294155939a1bcc2b28e5d042256347314153881623ea08fc21300ca1c0c33689cd11da047c00792a30ffa054c59e82fd1695054e10980650e0603547d0413985a2049c4e64137826e16a438141378bde04dc51a81550b4a16ac09893ed0b62054c3cb87950e7a1e84a0491b3272e131409c83d5108a041a0a9c155026e169409885b10b56054c9f64155826e19a4872818082a7516447686ff1e66293209bc669026e43949f641378a92054c2d29241004219a4a8687030b6204dc4e68205117e364420a823311da0e0c1c286d7168504de59e80210cd2543438185a5179616c409b87a11f46273209bc77f026d04368908f9481db1bb411a4021821a1694476810d2546055433694bf00421764076415591da04349518af082a70b1c5a8413783ca45ba086c013297d041e0e88066820b090c15f40119faa004207fc25f23b503b69f6804528d20492066c013018e1954066813281af071c48e40cd819a009414e8218819b14dc2d18def0f4a156a063c0130b0205cc32a85a525460ccc12087d50162303412b9149056a24c47418d511cc6098c0f486b319da012c08340b1810e026c04e80c702ca058c35d4081866617c2034ca0f00d101fe5ad82c714d501a62d49475198d00960768024807f11e49ed40258026009400481b70c8e193c616864d158200fc31880b10bde01fc55c8aa3026201a4a77887d14e501fe0098ba900262b0407b81b701020a5c37e831300fe305a058c64700261934012864f001200fc0588a95157220cc0988ce314be0fcc56085a9056a0d7c38240b18012004c32381b7004a193c6168631016232546458b390d460a5c7e940b180121854667864700260094099408180261192012c0810012191c01288330b6a069a040c0090c8e020409885b5252d02063238009036e193c616864d158218c40408a31154629cc17e89bc810314cc0db80ff0b6a34aa03fc533052e1b9c3c78105233900fe01f80cd001200fc2da864725f900fe00481b70c8e1934327803f158230b45428b0d186e22744fb403f807e00240098125097e1854856403f924e0cfa004c0b100fe0cfc16380090162191c03f86310cb60cfca09803f14fa035c4198a630f7e1a6446a89ac80ff02c401f80130012193432786310cda02042f7865b0f7e1f0434c877900fe04340338ab3151a29ac637932911d6545413385ad0502131426381c321321174007410d816200fc03f909d001202c401f807f0c62196c3dc87650e9e193c0868fed058e04da086c0b1007e01fc165864f021a310441a898a821b02c401f807f0596020431880090cb61ee4086874f0cda4ecc0078153106a25320a9c7b70e2a0a5c6b282c7039104361638b5a80ff02c4009862100fd0206058803f0012193c0408153021a10240aa80d71fe10556327840921a5054e17f80d71536290441a9210821b0024058803f01020b1c32794190e9e10d40868153171620d44af415381ae2e4441a89648103193c323863102a6035c604883304063af416582c701022e720a9c40b0026193c32386310cb61ee43a787650866427409b81530b420b1c41941538c9e187416382ff151a171c348413796b62df426388911e6102060408b82822f33e400940ed8c3a18840764105858e177207bc52b0a66321a074c74d054a) (q (ReplayFast.packedGroup 6 0x20ca03fc167001d011608f81368027106400740018142031c009800125460282000c07f0142004c1208001008a0a3c44183330c4a4b8cab2909123a611cc2fd8376808b09042d28cc107360ccc1a140018caa000402280130b4a06c413e82b504ce465409c8b2d15ba3b5c6db9596825f1324a09407f850a01fa06ec0471eae09da050c285025d0006009853d163a09040508045000224c46318333119d028606e8012800309f416780210026028415e85a30a7a195415a81eb00020754676933b06d63b3a167c0132a0614f4a828eba857b2c7400942ab98de4e64a0042a39b8a0082146d2f129a2523213ec27d050b004c04bc5370c6e4b8c04b956484fb0114aa340dd8b4a094c06e825684f345745994275895a003a137c6d9001d099e55982c7174509561868020839f2ce459a93631609072ea72825482f311e4010417188223bac89087cd02ae1d9418a8d1482cb47ac007415382ca09041d195650b3a0e6c29e8db6824b02c47ef40a58042081418780a51c8e3d2c66d410f858e02da052c021014a0d8ca4540a58042081418780a51c9633ac72340a5840a008418785550f0a1d0c2a480a5004208141878e47040a3d2c09240a587aa0f0c0878e4706523924209832f082e0cb402990d50cfe50e41fd93dd1e8a05c468983a519e2266480d80a4824b00847cd8e50821f13f472340e79d6e3ac424a8dfe819b0d741bc80208197106c29f8124816f28ec0668b81016e032c2d48b55059625640e581c5001e2dec1c291fb170e1324996901b0691033605b80cb00ca2df42d48b55112a406c1a4852b14760b2c4ac81cb038a020412095a5001e05e45bd8b870126132431d8313290600840a985430b5a19c43e6877f0546154a065d18d15ae28ec0658b7d019a2e045c189d304ce1e2c9fd8349203602da066c0b70b4a38545bd82410666039c51d80cb16fa2e0c5aa89d30f76099c14087a12651032e06592a32319032e8c68b8117062d5405b889501962dec066810f001e4d8c8fd8b86821f2b140ac8eba819b2d545c180cb16f60f7c5c080b7112a008406683490a6647542d78af70f4221cc00787950706162c11986d6819b16ac29a8bbd234a13940879021059d032e2d59491016f073c5c28b55016e073c0108b85012603345c384a501962df20e7cb85231a0f845c280cb16fa28ec04980cd170e3f9c3dc81cf16a9032e51d8b850596032c4ac42678efe099c93f834884cf099c5bd82050eca1dfc8b78b81048214f43ea85a50b3e2e1c24f83830c1a0b2c8d0812912b1099e1338b85040a1dfc8b78b811c2a462a133c2050efe15248b78b81163a09043ea85a502b62e0c5c386330b5a3cf4a4d82cd05023daa130d4ed0555097ea7682fa848753b4214423fa9da42b211ad4ed06950866a76946a842753b497a4207a9da447a0ffd4ed04dd072ea7691e4839353b417741bfa9da43b20c0d4ed0bf10496a76921c823b53b48ff40fda9da03f208bd4ed1ee10416a768f5081c7101c24c40b781c602da061d4ed0cd502de03f80132a0602dc09283fb020a045c18f85570ab20474010879310fe06046dc86eb082e030a0c0cf6f0ae60f2477c4125a9da12f403f81052046045a08ec07f064e045e08b807e820b302403f40b780ca01fe03f8045a9da01140c0812480ff01fc082812f016e3e5c5be40b7820a2b7431c8021037e2e5c244865b0f6e1d5c3dc8765025e01fc009811d039202dc00741c98912131c2088f311f4e1c741c18ba319e22e9a0dfc07f04c204ba082c105018e04ba0c0d46b00250416467941f00fe3e5c1f38013020a0b44a0341058cb21edc79c82c721a60ccc55d800f09aa3e7a03fc0210caa033400990cd0266121c1998105001e1ee43a787b100fd04a6199800e820b3e94aa6410382d2003a071c655056a0002061d4ed0a2502862d185770301008e0828cbe801f030c0df802300ca2e4456c8129001e2e2483f95af0392406c26283d50c7e4d7c5c6400f80461414007806507f6003c01080c30142024c241802300ca2e441f28f18814306fcada81288047030c094800f0042008c1ea95af17120f6c5ab402381862e2c0118b91018627540df80e301263e4405040e381862b640df8129212628f480d8407113a2e32050d4ed01862de40df810328e2003c0108129099e333c5c4402381862e2c01180e3060a28f406180a1171a06fc0819471001e00849428b8f0a7a27541028b5729be3432071c0c316f206fc2f7810328e2003c01081291cb6024c2678b8920fe2164ad7402381862e2c0508b8d037e040ca38800f0042008c0498311250a2e3c29e89d5147a08148c8828118c624c466040a1837e040ca38800f0042030c09485f3014256745bc83052816024a050c00f004206fc05083112b39008e7cb8128801f06fc7c881bf01c631ec1ab800f01862de4049863d00462e24266847703963bac4fa87b50f9e0c141ea875b20e60dda0e5c1bf00ca030c5c88357001e16b42db85b1171a2e3c5a4928c804706fc07180230251038e07180c3147a030c56c81bf0252197c80d89d50c3e2e3484981791139030e0e582c7153a072416380c3153601945508a2505a2371c4d840c381860b1c51241e5918a50320e6c5b10261030e0e682c715421afc0df810328e20b441638dc703c616b42d885d70185078e6dd92c483a3) (ReplayFast.packedGroup 6 0x17ec0a5807707fa52a49ee883900ba00fc007828d010202dc1a482c900190206010901b24a6405479383371bae113c784403f80420f542488081007e020c3ec85f7014a11f4740403f960200fc3ec8c15099e2ffa03bc02107aa145c2c29491001e01dc38f82bb00ba02040649189007f3c9c19b84d504ba00fc36a40c98042020c052838502fe0d8413340a5826228240528c7e810735cc7938337070a13546eb87db04b902063ef83491ae60e1409889fd014a314203bc021027a01dc006834880ef008403b84d5130a00fc4cf40779e4e26744cd8361273901a633280e52036197c31081471e96187ca6a8d750e4e16a400483f307e201dca94808100d2020c988860128ae06e409680ee81071874310800911021752034c65f0c3a406c6ba8f4b00ca24c4181929b00d24242040c62129aa0afc454816b047a052c181803080d316a400485fb02c100364a48925126600344c54055861e0082027c3770e5a0082004c0090b521c9c0c385ff0c0e174450782db009e12e42798054809f061c00485a90bfe17443038a0f1ec2037c0c380090b5217fc2e88607141e3d8416d82910b5a3fdc20e80830102013c01281910266401c14a80c90cc20b0c0e7823301ed013e00485a90c0e020403481870bfe17445078f6103620a4420e95a523f6073c15a81191a5e398c027818d009a547418d8fb11da9070e144802081bf02042e880de832304cc8928c8e82671a0434282db191d037e87a81d900410026040806900123d8416d89530006037ca2087312b4a058c14a862105861a0c11985ad23f6073c07bc3a1076203dc43583732471037e00482db1ec202f403480df026617ec17086870c424492099c5a900d20b6c4a980030c0206448df8132832319e432f813281bf01a400482db0e4e009434284f3098501d60e682c90629002603480df017e174ca1e82d90c9e0024343807509f5037e0348187184206442d480830e4e070ca4f860101be16b48af88e90466080c8fd81cf117e0ec20e1c081129641bc65380290d0d06462dd886701d61c220c3d04d010645ea0a5c187263504f64b8892312ea251c4b9813d12ed041679782a281cf13b400740818c6a0e3445c4069a3f6020202ac0250d0900ce69d93e91eb100a61da80810066072c019835d0666041401986e9074200a46f783b10a5616a4129828f04ae00ec04082cd0492027467a888328ae11cc3d48054806716a4082802904a6095c147803b0102073c001803300d2052c08c835d013a003c441883928ae0ad431282b91d521ea45f582f127a60de4073414b9106515c15c81c117a901a601985a9020a00a4129828f010201a4441817b0c4e0ae494d84b480d30d740408033020a0b3400181cf076214b402a82c5005223f43934055852a06441df40338b5204140148253052200ec04081c280530414040803300520b6c16c80090396000c034835d0b52092430d81350486083415a80550096052a034d17b001233cc034835c85d70f6c01041cb88c612a2014c10501020b340e58029077e1ba41d083b10a56080c31d82eb058e0cac04983130aa60d743be83331e720d9433a42eb8a560e2c033855306ba1df41998f392782003a0e5c35d020a16a430d8203039e000c1d8800f0396055c16983b305cf102c48741cb86ba041401982c5039602747be4249853e26020e5c003053a08320c8c00f06e20db41d588fa820b04141238241039e0aec019800307620d740ca8191098212ec084800f03960cbc3ae830c83970b1c09c832b0086024a0e1c2db00120baa0d9c731001d04161ae8241000608f401985a9020a16a427082b51af60eb2082c249041a01540e540818b520f0a019c2cd0b5206cc1e094570e4e070c01981051c361d8428c80250d0100ce147829119aa56940458081076245ec0e780c119e60b1c1a1813901260cac05b82050065070e14782910502070c1ac831501820b9c6798721068a1de41e38cd500ce56940e98731122a003a1e3d5491c3600921e1c1c506b90f062d486071ade348430043b387660caa1dfc27707770b1c17243b98b5224f21dbcd2f12a10ed6ad2835c87670b1c19740ff801e10640b480fe8617206400741cf9f420c2a000c001039d055600081548763000447041a38002068a1d7c00117e103de00080f6875b0004a43418d800206321d5c00112b90ea600084e8874b00043a443a180022b021cfc0010ad50e7600084ca873300045fc42d380020b4a1c9c00118650e3600088bc87170004a774389800224e21c3c00107690de600087f886e7000461643718002179a1b7c001142d0db60008c2686d70004a3c436580024f2a1afc001208d0d7600092e086b300044294355800221321a8c00109190d3e0008c5a869b000458c434b8002313a1a2c00115290d0e0008b9e867f00045dd433b8002300a19cc00116090cbe0008a72865b0004603432b80022d8a193c00118310c7e0008c0a862b00045244311800228c2186c00115090c2e0008bb685ff000457242fb80022c3217bc00114090bbe0008c7885db000459442e580022efa16bc00118350b3e0008c5e857b000463e428580022cea13ec001187d09de0008ace83d7000459c41cd800225020b3c001137904e600089e0826f00044fb411f800230f202dc6951b5e016a063cffb018102860008acf039a))))) (q (q (q (ReplayFast.packedGroup 6 0x73c04583b301ca16ac05980bf015a09748d283a081cb4a8c0e783b3070a382c11a85ab038a001404580e5010e027404d8401051a0e1c777825511b60b4a146c1c5234a0e8412e80bb04720b6465b8c9b06822f82072c3b3254608d42d581c5000a073c04582b501c90a26163832a81cb0e1470585ab0f3a278c8a28401234a087474780e51cc6339c11483ae84ef03dc87242658b5e0e6212ec4c509ea09742d782c7067d09762998d95021d05ae08180f702d5095e07c8f0684870b1c1a1423ba7d63c2c9cb4235879605b2113c3270b620b5a10acecd092a3802109c0df04e9000e1d88205000507de19083fa83b3004c06f843e83a7040c16241cd86be0af426382ce8397102c4a141c986ae0d42010c363004106de1b48020835f0f940104191866e00820c6c47d0041061e241802082ff1244281416f892213fa0b6c491072d003e257800e82d712c400741698966003a0b3c4b5001d05860b6800e82b30e44007414b89b6003a09ec4df001d04ce279800e825b13c4007411982de003a086c425001d03fe213800e81ef12ec00740df8972003a065c4b7001d032620f800e817318f472240a58b460432050c0091a8d020e163838e80f7190c7c740779bd216ca03ac541046901be0048c64808f15942e5403f8cda108a011d3751225001601f81cf00060024419832f00460ec4023806707be01bc03d85ad000a003c03a81f7068a131c9ce83051cb60d7203ac32f039e003c1c2883307be0c341c5840b274220ec9f58021068a1cec3b18cc9092d00160018005186a0d72002c075068a011c033802307620cbc001800910660014186838b10750016001806f00f616b401f835d083219349a98819276a4bb400280cb03f201da03dc003001220cc197804700ce00fc0e78023076214b403a94590f361d0c3c68305071607dc1a28db121de003a03ac00300de1934197803f039e0d641c18385001e0c5416481cd02b24d4c25d86d70c4e030c125823d0392046c863406f80060024419832f008e019c1ef803f039e008c1d8852d074216bc46f8af710e60e2c007838322c60d72023c02307620cbc01f81cf000600244198359036e003c1c28047074216bc383925f21c61e6c18683050ed607dc25e83a9207a43da023c32f007e073c0018023076214b4004883306b2562402385ad0bc2238c1ae802103be1862023c003007e073c004883300460ec41e186692b120cbc0db800f070a0d643de93d923760d1416c82db098a104406083a90ece1da41ae87510e82077ca339553004204246c58d190619008e2d5806f000600244198023074216ac197803f039e0f7c02381f728aa0d14010847d06ba42a407f40478a0a000c18a85ab007e073c18680750e9e0b2402381cd186a402c00793a1004101d6001800910660c540b387a111a901be03381c500e9011e1a280830619008e197816700060024419803f039e16bc29985ab06220bf414d800f0426019a001c023106600fc001402787be31bc7c286090f41008e1978027001e17bc03783b1004600fc18681cf0142497a013c491008e009a02ec8eb0eea1dcc3a79532804f09dc1d085b700de0ec41978355004600fc186838b039e17b4ace8c9d1a6a4b6c1ef83d707c606bc132822680470cbc13b85ef00de0ec401f81cf014214b403d8021004e0d1431e8d1b001e011c25c805d0742008c3cf82ab00cd011e19780b9008e0c14877404784ee01bc1d885ef014a01ec0108027068a18f401f8047039d02e603783b104ee0c3401f81cf01920d1431e840901720d72064c32f0bde0294186806f076200fc0e7807b004209dc831806707be33ba05cc52d0dfe1e5c3c787810fa20a54a6b90f2814b16b40ad80a080df09dc0328833014a00fc0508311007e073c29a8833065e16ac1ac863f05be0d1403782132696003a037c3450b5613940c5835900ce01bc1ef84cd0f6a003c9e381d305323dfc01040a587420cbc2d582770bde16dc08681cf02ce029403382131ebe003c048830c814b0e8429982770b6e0a6c18840918a6618ec383838508161e5c9f9928b2669020e0e9823a81035594405853d059a48dc1d0406f80de073c951807480df4d8c197400386ba00a40378215001e002418a85a9038a0ed41868067039e000c1d8852d04ee0c4431f82d101724a24a10406f805216a40e28991039e000c1d8852d001209dc1c18e3925360c0417c84c519c24cb416082c30742188411c8311263e18fc44d403f86b20904037883300520d74405946305860f348e08163141e00fc04d915e80df0d742f785a501021dfc03780830706054c68a4081862a17bc37b808104ee1f5409283a10622080c1b58f2d02cd02063d085a50482068c7d1816680df01bc007877f0eca020c13b933701020d12041d2a307621f5409294c5074102067cb830d20f649a40ab8067097e363a03dc277231e1e7c79c8315258a0c4203bc2c302d20d72037c33306b901a619382d7099a3bac841839f0b5a056c0e7405d9e721dc404840478a5a15348d1877d07063ce485d8cfa8047106402382cd22ce43dc6f2830506362fac9028c9d0efa13143b88cfb0706467401181ce808f22d469a403faa2e2c1a006cf9101ca19940a38f4b0cbe187c22085a92036494c6ba872700ca01bc0048149028201a403d86bd008e044400d8fdf04ae) (ReplayFast.packedGroup 6 0xc0818157114e01ac1d882330482073c29680810f361e3c3b587d107ea0cb416b824d064d01a600181030002229c03583b100d222a415f81cf0466031c068c06b076214b4001810302ae00044538005058e08746c0832a818f073c205827d0126047c0aa94e90f2a1e847d1813680d3000c08182350002000c0818157114e01a43b387cf0172073c2d2815328c60e0c2d6907b04fa024c96282fa81731f3c3b383f505ae089c19592c5067101a60358005076202e40e7852d058e01a205cc73d0e1e00040358005052a000c0b184bf114e0ec403a8203054e042488483a103ba554c03b40758b4a00740f38fde80d30b94a1182fe8007000425f88a700d60ec4001806905860b041198241000a0a540e7852d01021e5c3c787510fa202e414181dd00ea064a05cc3ab0f021044167834f016e4efc1a6407582120b4c163840b1a320caa034c00100d202e40e0801d00ea00b464940b9838212fc04e942b017243c203ac001114e12fc0348d8f038217a4001801d01de43c441c82dd0c4218940bf827b000a4464104406980d2424c03a40b9856e515c12840758002077400084bf114e065404d883900ea0ffc29240818b1645941134075800212fc0c981092b0201d403482cd003a43c46498621053e206c0404075859a000400e84bf017602f40eb81bd0fae560403a897f01dd01d600084bf2b02000c00e88a700d600bc01680b9050601d445085eb06f20ca4421816d108d02e60168109000212fcac08f9901030eac0358003003a0ec41b68081216a210c14a80050b5a0eec33987cd0e1a1d3c37a82a70a962f74169408180060db41d58001114e01ac1d881cf0a5a020414a86f5000a1f341cc82c721e60b92040c06b0762073c296800306da0eac00088a7058a08cc00280810b16490c3cb82cf28220a12040c21d039d01a63138001058a12fc8a8824b0185000e00084bf229e000400e84bf013a026c014814b000604f40634003800212fc00e809d0052026c001402980fe003c08680ee8007000400284bf1b1e052c72980290775000600080f702060074061800305860b0411c824b0c4e06540b4800f07962fd2001c003000203dc08183bf0052092c15b8811032900a616681cf01ee040c16286270c4218940b4800f07064bb40ea87c5266a09ec2bf83a0800704a4000c003000201a412082c300520e62034c003077e01ac1d881cf00d200a400295a501020e141444081800a0b0c119852d010a41f417f8185012501a61cc8001877e000c03583b10102073c2d88001063e0e149a5945906961e5c7cb873d0ea20e24a098d3b17ba0a940024001839e01ac1d8852d09924d8c034832d1f2e0cec205800104663f0419c4001899217bc16182c5059a0a5447d863f000101a69b185ef082218f403487cd0f2a1bd498286f081030efc00185a50482345485a82c3034618949719091000a01b413f87c504860be42f281710806043a001c0b905ee01ac1df815701a202e4001800505de0ec418f80811f2e07341a5849b22d244840e782d50741020618f8389282631742aa82e70f9a1df40e78763279e020205cc0d102ae0efc03583b1000a060c0e7852d039e1324000863f052e02e49b185b1277244843e6832d0eca3e5c898833a81730c9c1c290570172102c1a78f97023d060e00283bf0992055c0c1880b28c60e0c2d690a70ed60b1c3e986710c7e0bfa0c1c0d1000a0efc0b182c70656060ca2b87ee83070e6411f9363039d03460ab83b3077e01ac1d88085068603440e7852d036a1d9c00295a505a6060c17f40d1899200a458e880b28c60e841c185ad01a24af485341b5870a429c99b939b06963e5ca09408b85ae09f41ce81ca810b0b1c002406ba546022c0028085003a09dc0da806b077600140e7821507420dbc0978288842b001414481cf05a60e1416f81cd073244347ac41b584ee021404592a3039e06d410a421d87320b1c2d882e4836b00141448399058e0b949a580b7201606d411d828304aa0b4a10ac277010a022c00292a30413073c1d0836f051214cc16382e51a36024405b8283012507ae9be828883ab0b0c0e082dc825f0e14048812f2659021615a808481cb024c7cb80b6810b0214045827701ca0a342d581c5000a4a8c0e781eb015a02f43d6825304120e8411181d48413177c8dd41eb810a16ac0f5820904b107ae2d5827701ca02140f592a302da022c14681c5013a026c20080c102c60b6c5e98561063a0e1c10a8ec2841316ac0458277254605b40e28005039e45141d982c7070a0cfc42d834283d702ac11c82d904a6248413986210d11021613b80e50b56071404592a3039e00141048085017e05b415a83af052207ac1d0821f23290216045827701ca16ac0e280052546073c04280ad02da0874148c2b5058e0cac1a183851d8e131c05b900b067e0f7c1fd8ec283d707ac19c82ff05da0f7c1c282871d864514747421d841200141d0821d056a0ebc8ca82c705fd0216104808b04ee16ac0e292a3039e001404283a1043a075615a83af0522465419c4085838a193414982b5075e3f5c04288ad03a902161fd83870d7a0212148c2b51cc60e841d28533232a2bac0f5428d8b565462072c08b0b56039418284c5038a001495181cf00d60a2412ec38507320b4c369876907261d043c6423588160b4a072d2a3000a)) (q (ReplayFast.packedGroup 6 0xe041bf805705e202fc00e8040817f0e041bf82f100ae46a45e940bba842040a05cce1919a608a470e402b80ce56bc01580010cc60b24041891d0262406c2029014805700047c8800120360c1cad791f1125602dc01581fb1ce636fc05c844f1ce902e60008e731b7e114473583cf0af61b740a88e6708623612015cecf027e04ec01591131c3236140ba8df68163024c1688a20815b01cc35481c881572fac1b34047817a02b405f83c5008d02a600080df002610f418d8069203615ec6f0808c814f3c3479280211a1d02868738000811f28a4517959d145501ae80d800080b7131426480f700d501260d78d70808f1c24046403fa6ea169409282411fbe518c66082c311fa06040f3402b8442087c05d802b026900f623b8348807700fc0238a0c803701241944017800247ec32f86210c3e19942608669007a005c00681491fee181c090803a802f000402d865f0c3e006c01e806522f6005c33284bd0c4213040478ac907e20fdc1dc80a11aee00ea050c00123f60d6a02dc0010cbe187c00b801b007a01943328649098212f4034866910f6407c02d820d013e38d401d408f8002197c32480690cd217fc1bf83d121e9016e0008669001a5484027403d8002199432f861f098200f201dc03d0cd2006c00b803b159253f4303403b8cd2096401e8065003610ec25e806900763924a8f814d013e4f7409a403b803600f406f84bd063600ec1f88069001239541ba922e807719a412c8017102e00ec00d843b141e08f47dd403d802e006c06f84bd0cd200f402d80d9011d016e02d820c811f0004034801b087600f405090751a5e2b2405480ad011e0532050c001003619a403484bd087600f41368259029a2bf466b87ad011f04d4724901b21e900f6000801b00d231ec25e81f701be027c0a4922f000247ec72a8374803710f433490f70882476c00b801b236e013401e8afd03ea411412c403d8002026c02691b701be19a40348009001a406c72a83b922f654fc2fd80eb051e197c082861d005e24c40a280ab184202840cd80a7007a336410d8bb10a12023c03340ab9afe1fb418140a18002406c1be8d0b0b32380c00492711d1643449ae896281371994000404d800231ec024c06507f5006e000844100d2199432f864901b6051c0e14017800201a400d801720360c8c22080490209005e00b84410092026a00bcde5098212f400b8069087601340508e3527ba24fa050c04d00d2027e000865f0c92070a04dc0010036015c80d82a2804f022401340998d8e044a046c0130425022e287860b23dd0016a168004810f102431e869280ff16ac03f8077256a05a2000c00106b902160e0816e81031024413407f8b56188c07f8ebb05e901e60c38fec80ef05a49da800e80db0904a31880b079a0b0c2d2834700f201dc0b0809f003601b203bc24128c6202c1e685a500ee3d4c715407984820afc14f82c3101602a404c8f0702b22faa03ac2410b4a175445495370156515c715406b8206003a034cf911f2e0d7202dc02b053a3dd40f995371e0d009e0468168804b13240134005800a1482011c3cd00d900161d3817e800744940bf400180f200047cc80791f2e016c03583b1000614b400280750205000603c8f9700b60094000802305b6000c002806b076201a465b810300fd01a6034812c80ff00048b982d914a213047cb82db000616040358cb70182004c0708169271a4bb41bd40798002008c02d802505b60b640358003000a0024040810301ee04b403c8195071a2fd203cc0872335016e0008023004a19f416d82d900d612fc273805b041e454c060809b2aa6065415c820709c612fc33e83ef0a4e097c3f988b280b7139c1c681de804b016c01281dd19450096000805b004a12fc8a984a680b700040018005001201ac03c8081020603dc007816b00fe043404680ef2856016a040c3b107660e14163833f0686024c20583130f1a1cfc39e87511a760a9468c407980d60ec400180051f2e01a41854075821e0a241c282c708220bfc7c5834280d301e41638393098e02da011c0030002001403583b100d2008c03a808102064e94160408180120204344864d04ca0e82040c3b1098a01e629682c705fe0cac05b8297070a19146c4407580123e5c3de9079098a039c163832b01260c4c12e402380d60ec4001852d004608cc2c587970e7a00141639281027101a6011823300d60ec4001852d000a16b42c5879b0ed601d40ab8103058e0bfc195950b00d101d603583b10006008c2d6823926ea160400080050582188434280a1098a01d407b81330186177c12581db22c101d629682330b161e6c3b582c705fe0caca858f5901c901a69cd80e480470afc31082c30206055c03583b1000614b400080050d0a1a0c26285ad03d5000e000800900d605cc0e785a50faa049412080b10362303466b82b51cc63a0c6a8826303d21acc67680dd1b3201e416c8022800300040018219039d000e00180010206229c034828300ea047c20580d080eb0004034828300d60ec429680030206055c04585b107660e149f982d280d300140878069059a000c0818157058e50541724069800201a41418003020601d42088085016d01d600080690506000c0818157097e229c03583b101020afc9ca8627052a0eac05c81cf130e01d205cc52d0f0202e2040c0010506) (ReplayFast.packedGroup 6 0x14ac009809300ae14ac14b863b08120a2c04380e90e5d004e7cf82b100d202dc22984d50dfa004c06f83050879015631d829701fa14ac37a877f058e023c108920501b602a402a8060811f0b1c07e8297011e04040498057021706a429581790c81040607e808f0a560a5c31d856500d202dc0c8856f0f161e4437a869d080e104415980df089602e4784408f81fa14ac14b85bd0c7616b404782cd01b602a4a37877d0216024c042861f0201042eaca946316bd040600b843d060a1bf2054c0b70822102404981d90152026c0808f090896375a080c4550892378a047c63b055e1c5c38d86f50f12101c2b78335011e02dc22a8411081211240498de301ff026c0ec408f811e131441840fd8b7a16dc2d682c70aca19b407e8065014a2ed207ec66d174e22945d280fb8b42518c848824101ea20e431186250c3a35dc13040f59982518c848824128ae1894a9b40ef80b2450205ac01701de02d204dc13b013503ce0a3809a81e3052404d40ef828a026a076c241058503860708a3681d703ac076809312aa257c48f808100d62582040c2970c7e49fc295821101021df4038c0b700e209aa076c2c701d72474495808312c61014073c06b2029039604d958d0209038e85a88a9048239840dc8ab481c30f7c5234077820601da06ec017087d036666b945681af0b1c4ed40d382620b1c5d640cd858e2b9a039c2010d4201ca064cac3058e2eca060c21f044200bc75940b99eca444413a40b5814210fa051c02f003214c2014c0292402269a04fc009137d027604981a904aa2d6a006c0db013d00060068000813356d40004095816a0002047d27b0001022e3d58000810b197c00040718c960002031c6490001018616389ce805747ec0004029858e3bd2007c0db000200ac00780b1005250140308a1b016e13343da84090a1e16b43bb875b29e6116c19a82a90f0214a42b391cb1485018600094050056003c058802905a2288c26687b50812143c2d687750eee1d3c3ad843329e60cd40308191035228ac9468a2880c30c141bb402988ee036ca3b4011811e0b445238a432b3a2902007cedf002200ac3368ecf059a00a40de85e528ae09ec09f806123e2003c0a0806300e2134c2688085123a025428480b8810b021428481c7012a269a042ce1d1afa3864669810b045d01c6719871301ae269a031cecf0282444c2628467019a0c14045837f030d003e767866d28c204fc2f2827f04f6096c41c81bd157a515c09182cd00c601c400784c521e20a5434b81411436269406e892880e30404162400f8002032400781670cd22b1c162847b0729018e282866d099205bc7088e331b4a3a8c73a8e871e3a06740698175202e03cc03181e9046e3f542df80a280c33b3c014866d28c204fc2f2827b107206f455e945702460b34008802b0a0a05040308085058a064c313829501ee016c0b7869700e10216282866d02ae040c264942102de01c638989a480c33b3c014866d037a0504a30813f0bca09ec41c8abd28ae048c166802b0a0a28844d68095017214243898697010a0a540e9402980560044014806100e200040ab82cd0a0a19b441c8a21020613240428c29282a1f3453b87650c96038c2374071837219b415d8157059a14140dd883905ba040c12d827b09920214a108da51bba39d4743812b03d203b43664061859a01840154029859a00ac0148061a3e206ec02b82c901b624ca02bc0011f2202da014c173059a004401585050cda20e401484c9010a36946ee8e1101e23fcc88e86ef08ee026436d40298cda007428280f70fae065c8788627001e02740384011805614143368ecf00ae04ec060801100c2046c00e80f7005201c6000883902f60704809864b019211c417c8c9280c30044060807100ae3b3c0a2814702760b34084802b23e243fc07081c100c2142419e80d91be1038633682dd28ae09ec06d8933016e26bc06ec1c70171036e7c8800081b3069406c40118182015c3368ecf1072051409d82cd021200ac28284c9002247c487f808500c300046ee8e331c223fcc0e38177016e35843258d9d01fa5512008c00100561324060807100ae19b4767883928c2051c09d81730022394c6ee8e1120363fcc22390f50319004600080570cda3b3c00e811b02e600ac26480c1107205140a3813b0a0a0b14313862117d604741748011031e543403082dd28ae05bc12d827f0e2637740d68e111cea3a1c78e89df01ea07a42d8823680c3030402b8ecf028e04ec16681090056070466b8ddd1c221c4c7f990ff135900460b9819501b607046ee8d051ac2384473a8e8700c200d407a911d03d2004206dd45722e9030633680571d9e20e4a3081470056141415c81b914ae515c13d80c102e6040c0c484c902de34146b087130d49030602b866d0372515c15d80f91b565514128407180ae19b4767883928c205140a3813b059a042401586ef0182376c6818e31033e036470782b901f206e40818a571b56515c13d8e4d1d4201c473940d9948a03d40af40d1a54e024a060cdc1144202c441f4057821200ac76781470276051476f80b1017e015c6818ddb1b82030450d82ad1ce607e406382bf0c4e188407d81ff1c9a08ac75040c782060b0a060ce3105a20b8c0e38ea11252040c07b82c3048e065205fcf8d134d015e7678edf016200ac0c381470cda))) (q (q (ReplayFast.packedGroup 6 0x3c0029275007e01849ff82c7177a47b42da8bb516c22ebc31185390002006609780f700ed003e005800513be0684030800f058e2b8c5b0808100d62eba007c00524ea00fc0988061148e277c517840500d62afa003c3fb001d00160058061000e00141638019026216c402a8fa303c61e84510877f29ea287a02ac005058e0064098800700aa233c7db8bbd01aa405202ac061000a0b1c00c81310b62001c1438055177a47b42da81fb0612189403380f101e64f340b2936314d901560308005058e006409885b1000e0a1c1928a288033001401f8082800b002c049807500c2001c00c806d001a0c4c00282330b062b84098808100d62eb2002c00b012601d40308007003201b400683130a920154166800501b602dc31e81d11a662e6a02ac055057d01f69f48c4c801b002c0498a3715a62d7c10292810c7e0a5c2d8852d117e1e0c9b486e704660b34006406d8056169412080f5198209cc445403f998200ac06c803e8033002c03a8093000e018401590d10032258c7ef8cc101b201b200cc3130a9216c4a7a92db0efe08cc3d085f50502094406d806b1a5e006203ac075000e01845ad8def177a47b45af8b5d010e2b4a03ac00700c200ac03a88cf1bde2ef48f685e312c607ec80a86250b62307c9e6407580ea001c030807d213a2b6c6f78bbd23da2e6c5cc80878c4a007a03ec061010a01ac10c85b50c42099c5d2801f15b901d61ef80db001614140498061005602dc23b84cd1e4242cc78c4007801601840158029003a001c03e82c713b237bc2da89dd139e01d44eb407d801626d46f785b5026226ac0338075a6c603dc081807e800f002c0308075012627043fb806b13b6001c18989ce80eb018416389a500ea4b143e6877f00fa01ac4db407d801626b4aca89aa80eb00044db80698b5a16c42eb402f94560b4452140198016390410f8019005e0cc40824005810a018c06d802b28c2036441c806901e203cc03a8521000a394c0b292f880eb19a425f83b680d31164291406180c200ac4df8acd149601d40988a3301aa01a203ac0970056018456689bf1576292c51980130b5a3e8c3d1877b2b5201a60358ac280c300ac968802b00c201ac064406180d2018401589bf00ea08149694075937e084403a86f70e2e1e2c116807b27f60a0414382cd1772169412087ff115101d63bf910925a501a601580690b6a49c2034c00b00d2062c035821f01b609a4030802b137e0b1c4978bb300e711dc2c9406980564c3a030c02b0199013600580b1150d011e6a780b6808b26d45598dc7148100d60e29274804f040c07b8194802f1314264816a801b102c063400b80d6003404a8109016a366c05090f7060a021431084bd1bca00ac04c80f321ca4c1c00590bd063609e403a8fa90bc602ac06c927100fa005c01d8a5b008a176c00a401780d2025404d80b51b36028487b8ceb08563c346878de71ad23c9422880350159002e00684bd21ca025405090f70016407c822400b801a005c04a80f300d2026c05a8d9b014243dc67584bd0a42009c0538c9f0f8a39043af800b0042333424984511389009e00684bd0142379405a8d9b01324c1c04a80f300561c9caac91170075005e25e80b51b3617f4061400d8142003407980dc801b005c05c83fb0019005e01380a100d2005c042802b087a379421f86210636011c87a80b3017a20e4020825721e1011e0508017087a0c6c21f8de50056009c02380b3017a20e402082570056021405e862121e1011e02380170e4e0214310802b168243c2023c0a1002e10f418d843f1bca00ac04480f9006202e420094611321009e050806901be009c030826f011a04640b08de1009a0df4191831b00562f1c1bf92f10fc6011c112840128c2028a026c061011a037c0398087014210f40269342810f0284221804d1d4e06fc0ae407380d2070a030c06900c2011c0e18069101d0186034802b2a520156310808480a70b1c571403981b62a4a019c06b0002099c0008e03002a00042d685a90cda40548bd872701f6071482f80f700660b44163813114da019c3f88a7e8067290c5d68b5d1732024c10284c900650056000806b15be0b1c5154013a01e1694120805528c500060308013242a02a403280130b7a17042e185650b5a021c00a8001126216a49d7808a800302e406d80c11bc2021430e87270cd217fc4b3859900022c2c58b8b2708ee539a00ac0b9010a18742d680650aca03f4074808f0b5217fc000837d03da00e400a833105e616644a78b2a802b017c2d485ff07e2180400a8053141e07840cd80c500e503a606d80651262550c07440fd81b6087c01781f101d303a408240878152021c05cc0170e4d021e2d685650152036c043806503f60ca405c80e903da06dc89940e98002013a05cceed0ad239a2054c0130b6e470c030408f9c7e15a472540879afe053c1a94061802616dc2b2866d0b5a242c571885f00ca03ea009c061002616dc52385bd026216b403288150cda03ea030c0130b7a16dc2d6866d026201842d280831096518c1209091049218943f185d504e20e6a030c06522f603ea02ac0d90f75004e163808f0ad203f429582970c761594009866f055a015437a875908be015a02ac0550126102402b4055880e01a405b80a90822037c05c80ff1bad004e16380fd00aa1c5c3e6863b052e) (ReplayFast.packedGroup 6 0x3e0018011001e01940358ab2802300ac0078007002a019455d801114510056002802b000e2b34517801180020844168801080271ed42668eeb11ae0f543e783050eb653cc19a804e80230064962400f8006002c00985a9001e00240088a87035201ac56185491466084400a87870df608c4140872703f604441948cdc802b002c008800900d62b0c00a8a868027002c004806b00222b0c5438013002b565453a40138016002403580111586003c5198643042214ac54381a90efa1e143b787550ade00847f681b324e1004600585490066001c007806b00224b143e687cf0efe1d3c3bd95a914fe06a48d981310026019c10c80828027002c53f800700f20b24094893a8023002c2d48a2b144214ac0d486630a9a06cc3c281c50eaa01e4033400f80d6001c2d4800f07e6259c01b95af07a6020c037400f801616a406d806b0012019c929800f150e28cc54b80731585003e04286310c3a1884004806701b607f40058549006601ac003852d0022003c0e3801305a210149218a7f127608cc01c82c48027002c5108a232b46287a008c00b000e00442028a2108ee288a008c00b007a29fa007c549006601ac003910b036640542028fb6801b13249e440078056292c003800d00d6290a006c00b1482269c0498001143656a43c5877f2b2a28da003c9a700ca005a002c5ef000701ac00580030022001c03080050056003401d8029001e24c400989c71392270c31d801c8027002c31f82c7012600744eb400f80160014003801100060034014802b0bc639742d5818b04165464007802d0a723aec71080af003640840a180d6801b00ac0528005005639840094003800a00ac00b8e61001a000c009c5a50482004c6db8c0d0ffe014415f94f10745000e0058003000a003472e80171262004400380610056178c00a82c7202a024c56f8b990c7e007200ac00b0c7639fc163821101262b6c00e868e8007003400b800300c200ac2d680010b62004c069400d8016001400b89310022001c001820300c200ac1638093002a16b42d8815b17362e944b180310206055c006807d22a900560058011000e00141018061002a0b1c04982970c7e005c498802b003e2e5c91780310206055c5ac954308160b9c18986fd17363bfc29480232ac9007e0058007000a018400a82c7012618fc00b89310056007416580ea803b00c4081815709924af48aa4015800e0b1c0308017002a00144988011000e000c101802b15ba2b6c347803102060094569401780d6002c008800700c2000c0158017003a0b1c093809311562e640528bad059625840138b5d26c603dc03f401d803e005c00880610006000491b8dc70fa22b6c34c8c6f15a5005e166801d005e00d4005885f00222b6c049800700c2000c00285ab04160b2c4a28041005a14e495a8ebb002e061c0244035858e001a017c01d003f001c1638ade803b002c1668011000e0184001800500560b44049801d0fb222ac05285ab04162eb42d882cb12c201040168539256a2d7475d8017030e095402e401d800a3974030802b0002084473f80a50bc5004600884bf010a1884031800700c200743478963202a007c014401d802202143108063000a00ac05280e28023002c0038061000a004487282cb01d61a3a008c00b010a045c03185b503ba24c40cc954301e60392003c005000e019c00882cd00560074030808500c600bc00080bf0c42036c00185ab0b6a0afc16080c302fa09140ab80cb2242011a00ec0850c3a18840318931057e07cc0778e3701c9004604280630006001410180610056004400e804510ee28ac4db81e30b5a004c52d401d801601840038067010a018c068801d0262296c03185ab0186071406590d10122405200ec0610006001c033808500c600442d181c5010500464d380351485001e0018061003a00a4003803501cd001e005801d0cc614140028061059a0b449ba8011041600fc0038bd28023002c00e88cf0cc60184168920d21a20384189806b002100fe005801d059a4dd4331806105a214140018005007e001e016853901c23aec003403f8016082c0ab9375241a10e45f08119048213248aa89630ed61f4c9dc40359b8e049c50d401d80c2000c0158035017e013400e81570206455426487690ed61a643e99283005e01a4338863f1f46286a00ec035059a00ac00e850500060014030803105860b04076802d126214e40fc86270c42123c75d805b005e041c780403580c2000c01a8a1b134a371c0358a2a8073055c081915509921dac3e98676806b002c015850500060014030863f006a00c401389ad01a201a40f1809280633dd4018403580560074001800500c200b44988539254601ac75d8a5b020e1db2018c00f0096016406d806b0209003e00e8031180a04548c0824928c220e458f4003807e000c033800f0071009e0ab80ba800749d4002802b01b6021401a84bf03ba41fc310824f074e000c013400f801600fc5178061148e0b44541800f03a229c201fc00b0342014c00789df058e036c04280b700c6102444e8bae801f471493a8fe913be0184035800f148e2afc18c82d1000244f400cc82f0f9e183c392400f800a01ac72e89df00c200ac16392a3175e178c00081a6800b002c007800524ea00fc0308055156e04c45388bbd23da16d455f8a5b0c4614e400c40558016)) (q (ReplayFast.packedGroup 4 0x4c004801700020054006800b172e024c23b8056801b229c0014009802a003c0098001002e2b7410885650006003400485a90366546c06d8bab03622e5c72a84c91cf100360058093000600240d98bab114e2e5c5ad809d030e0bac0064015802a005e0328017001d005600088ce80270b1c003400f8002001c001806513710006005800704d2001c000868f0056004c00780010a56001c00182c7054249fc57381b30f0618ec20586e68027001c0078001008614bc003400f800e51f4000c0070002003c295889d0422102400985510efa0b1c0384013913a1024206840f0422081432182970a560c5c21792cd0df23184385805f0dee1c5c3c5822d00f6242415982172b52368406786cf035607bc1de8e568003001c0008013040a2274ad48019085e31843c54013802a14ac003800301b6004c204810e8027036c0008643052e0b2c37a8013123e1f3405b951b1dd6275a00ac007002a036c087401998ba1e2cad44015800e0a5c08540138002508ca26400f813e000a003c003001e001c4538028800f003c00180290016003c4d6800700ce061c00489bf00ca26d40d481b309924f2417589aa802301940014007801e001c0018009137e01ac4db800100220b24a8d891c8023002c0078003001226fc06d89af0c7a26b403384770025) (q (ReplayFast.packedGroup 1 0x1c16380050006002c06d80b7001200340158093000216a40358b5d173207945d9400d800201ac5d788a70002001c1658960801300040358ba28003) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31243 : (runProg 6 (evenMask 217) (s31243,get4 s31243 0) p31243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h86 h90 h91 h93 h96 h102 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31243 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5170 u84 84),Z859,Z859⟩,⟨(R Z2080 u102 102),(R Z5714 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7357 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4424 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5378 u90 90),Z1182,Z1182⟩,⟨Z2250,Z5854,Z2250,Z2250⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7649 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4647,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1704 65),(R (R Z5458 u91 91) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2452,(R (R Z6872 u52 52) u116 116),Z2452,Z2452⟩,⟨Z3522,(R (R Z7821 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u30 Z664 30),Z5018,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5621 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2719,Z7088,Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4274 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5317 u90 90) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z7446 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4446 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1294 30),(R Z5394 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2323,Z6002,Z2323,Z2323⟩,⟨Z3351,(R Z7723 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z491 u90 90),(R Z4909 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1752,(R Z5484 u91 91),Z1752,Z1752⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6907 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3618,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z713 7),Z5052,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R Z5637 u96 96),Z1931,Z1931⟩,⟨(R u126 Z2800 126),Z7158,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4298 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R Z5346 u90 90) u96 96),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R Z2186 u108 108),Z5790,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3032 57),(R (R Z7520 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4467 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5410 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z6744 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z580 76),(R Z4950 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1793,(R Z5589 u96 96),Z1793,Z1793⟩,⟨(R u121 Z2548 121),(R (R Z6969 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5089 u84 84) u91 91) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2007 71),(R Z5653 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,(R Z7223 u108 108),Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4325 u91 91) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5362 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,Z5818,Z2226,Z2226⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7593 u28 28) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4584,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1609 30),(R (R Z5439 u91 91) u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2432,(R (R Z6837 u52 52) u116 116),Z2432,Z2432⟩,⟨Z3470,(R Z7791 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z626,(R Z4986 u96 96),Z626,Z626⟩,⟨Z1825,(R (R Z5605 u96 96) u102 102),Z1825,Z1825⟩,⟨Z2611,Z7028,Z2611,Z2611⟩,Z3732⟩,⟨⟨(R u76 Z802 76),(R (R Z5125 u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z2045,Z5673,Z2045,Z2045⟩,⟨Z2869,(R Z7287 u108 108),Z2869,Z2869⟩,(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z897 86),(R Z5183 u84 84),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u57 Z2086 57),(R Z5724 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7365,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4429 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1201,(R Z5382 u90 90),Z1201,Z1201⟩,⟨Z2259,Z5859,Z2259,Z2259⟩,⟨(R Z3263 u125 125),(R (R Z7680 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨Z1718,(R Z5468 u91 91),Z1718,Z1718⟩,⟨Z2461,(R Z6878 u108 108),Z2461,Z2461⟩,⟨Z3550,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z683,Z5022,Z683,Z683⟩,⟨Z1894,(R Z5625 u96 96),Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7126 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4279 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R (R Z5321 u90 90) u91 91),Z976,Z976⟩,⟨Z2131,Z5760,Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7451 u28 28) u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4451 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1353,(R Z5398 u90 90),Z1353,Z1353⟩,⟨Z2336,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2336,Z2336⟩,⟨Z3359,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4937 u90 90) u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1759 u102 102),(R Z5492 u91 91),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R (R Z5076 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5641 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z7167 u108 108),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4303 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1108 86),(R (R Z5350 u90 90) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2191,Z5796,Z2191,Z2191⟩,⟨(R u121 Z3046 121),Z7549,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4512,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5414 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2404,(R Z6760 u108 108),Z2404,Z2404⟩,⟨Z3417,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z589 76),(R Z4957 u91 91),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1802,(R Z5593 u96 96),Z1802,Z1802⟩,⟨Z2560,(R Z6995 u28 28),Z2560,Z2560⟩,Z3691⟩,⟨⟨Z778,(R (R Z5097 u84 84) u91 91),Z778,Z778⟩,⟨(R u71 Z2016 71),(R Z5658 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,(R Z7251 u28 28),Z2854,Z2854⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4338 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5366 u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,Z5831,Z2234,Z2234⟩,⟨(R u126 Z3207 126),(R (R Z7610 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4594,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1659,(R (R Z5443 u91 91) u102 102),Z1659,Z1659⟩,⟨Z2437,(R Z6843 u28 28),Z2437,Z2437⟩,⟨Z3489,Z7798,Z3489,Z3489⟩⟩,⟨⟨(R u93 Z635 93),(R Z4990 u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1833,(R Z5609 u96 96),Z1833,Z1833⟩,⟨Z2632,(R (R Z7036 u52 52) u116 116),Z2632,Z2632⟩,Z3738⟩,⟨⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2053,Z5685,Z2053,Z2053⟩,⟨Z2875,Z7293,Z2875,Z2875⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4262 u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5188 u84 84),Z926,Z926⟩,⟨(R u57 Z2095 57),(R Z5742 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z7389,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4434 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1224 86),(R Z5386 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3321,(R Z7692 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z462 u12 12),Z4691,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1726,(R Z5473 u91 91),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),Z6887,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3568,(R Z7837 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z699 u94 94),Z5029,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1914,(R Z5629 u96 96),Z1914,Z1914⟩,⟨Z2746,Z7145,Z2746,Z2746⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4287 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5325 u90 90) u91 91),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2151,Z5771,Z2151,Z2151⟩,⟨Z3018,(R Z7479 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4455 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5402 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),(R (R Z6622 u52 52) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,(R Z7742 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z526 76),(R Z4942 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1763 u102 102),(R Z5498 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2516 57),Z6929,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3651⟩,⟨⟨(R u71 Z733 71),(R (R Z5080 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1984 7),(R Z5645 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,(R Z7198 u108 108),Z2827,Z2827⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5354 u90 90),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2198,Z5803,Z2198,Z2198⟩,⟨(R u121 Z3058 121),(R (R (R Z7562 u52 52) u108 108) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4539 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,(R (R Z5431 u91 91) u96 96),Z1560,Z1560⟩,⟨Z2409,Z6786,Z2409,Z2409⟩,⟨Z3427,(R (R Z7763 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4964 u91 91),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1815,(R Z5597 u96 96),Z1815,Z1815⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3710⟩,⟨⟨(R Z783 u12 12),(R (R Z5117 u84 84) u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2022 71),Z5663,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2859,(R Z7261 u108 108),Z2859,Z2859⟩,Z3884⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4359 u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z5370 u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2239 u108 108),Z5837,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7621 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4619,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),(R Z5449 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6856,Z2441,Z2441⟩,⟨Z3501,(R Z7804 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z647,(R Z5002 u102 102),Z647,Z647⟩,⟨Z1848,(R Z5613 u96 96),Z1848,Z1848⟩,⟨(R Z2638 u52 52),Z7060,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3757⟩,⟨⟨(R u65 Z840 65),(R (R Z5146 u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2062,Z5692,Z2062,Z2062⟩,⟨Z2888,Z7302,Z2888,Z2888⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4267 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5192 u84 84),Z943,Z943⟩,⟨(R u121 Z2115 121),(R Z5750 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z7418,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4439 u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u57 Z1250 57),(R Z5390 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5872,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,Z7705,Z3335,Z3335⟩⟩,⟨⟨Z473,Z4727,Z473,Z473⟩,⟨Z1734,(R Z5479 u91 91),Z1734,Z1734⟩,⟨Z2484,Z6896,Z2484,Z2484⟩,⟨Z3575,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z704 u94 94),Z5041,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1922 u102 102),(R Z5633 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2766 u125 125),Z7153,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4292 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R (R Z5342 u90 90) u96 96),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5782,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R (R (R Z7484 u52 52) u108 108) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4462 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1485 93),(R Z5406 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),(R (R Z6729 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z574 76),(R Z4946 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1787,(R Z5506 u91 91),Z1787,Z1787⟩,⟨(R u121 Z2541 121),Z6940,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R (R Z5084 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),(R Z5649 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2831,Z7216,Z2831,Z2831⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4317 u91 91) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5358 u90 90),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7586 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4551 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1594 93),(R (R Z5435 u91 91) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2428,Z6798,Z2428,Z2428⟩,⟨Z3443,(R Z7778 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z606,(R Z4982 u96 96),Z606,Z606⟩,⟨Z1819,(R (R Z5601 u96 96) u102 102),Z1819,Z1819⟩,⟨Z2605,Z7022,Z2605,Z2605⟩,Z3718⟩,⟨⟨(R u76 Z791 76),(R (R Z5121 u84 84) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z2036,Z5668,Z2036,Z2036⟩,⟨Z2864,(R (R Z7281 u52 52) u116 116),Z2864,Z2864⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4367 u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1171 71),(R Z5374 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z5850,Z2244,Z2244⟩,⟨Z3254,(R Z7627 u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z418 65),Z4639,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R Z5453 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2448,Z6864,Z2448,Z2448⟩,⟨Z3512,(R Z7812 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u30 Z655 30),(R Z5010 u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1866 u108 108),(R Z5617 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2662 u116 116),Z7074,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩,⟨⟨(R u65 Z849 65),(R Z5156 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2076,Z5705,Z2076,Z2076⟩,⟨Z2908,Z7337,Z2908,Z2908⟩,(R (R Z4138 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4163 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5175 u84 84),Z864,Z864⟩,⟨Z2081,(R Z5715 u102 102),Z2081,Z2081⟩,⟨(R Z2928 u128 128),(R (R Z7358 u28 28) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4425 u96 96) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,(R Z5379 u90 90),Z1187,Z1187⟩,⟨Z2253,Z5856,Z2253,Z2253⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4651,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,(R (R Z5459 u91 91) u102 102),Z1706,Z1706⟩,⟨Z2453,(R Z6874 u108 108),Z2453,Z2453⟩,⟨Z3524,(R Z7823 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u30 Z669 30),Z5019,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1871,(R Z5622 u96 96),Z1871,Z1871⟩,⟨Z2731,(R Z7091 u108 108),Z2731,Z2731⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4275 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R (R Z5318 u90 90) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2125 121),Z5757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z7447 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4447 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1296,(R Z5395 u90 90),Z1296,Z1296⟩,⟨Z2325,(R Z6014 u108 108),Z2325,Z2325⟩,⟨Z3352,Z7724,Z3352,Z3352⟩⟩,⟨⟨Z493,(R (R Z4910 u84 84) u102 102),Z493,Z493⟩,⟨Z1753,(R Z5486 u91 91),Z1753,Z1753⟩,⟨(R Z2504 u128 128),Z6918,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3620,(R Z7850 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R Z5638 u96 96),Z1937,Z1937⟩,⟨(R u126 Z2803 126),(R Z7163 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4299 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),(R (R Z5347 u90 90) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2187,Z5791,Z2187,Z2187⟩,⟨(R u57 Z3033 57),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5411 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2396 u102 102),(R (R Z6746 u52 52) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3412,(R Z7754 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z583 76),(R Z4951 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1796,(R Z5590 u96 96),Z1796,Z1796⟩,⟨(R u121 Z2550 121),Z6976,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩,⟨⟨Z758,(R (R Z5092 u84 84) u91 91),Z758,Z758⟩,⟨(R u71 Z2010 71),(R Z5654 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2843,(R (R Z7236 u52 52) u116 116),Z2843,Z2843⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4327 u91 91) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5363 u90 90) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,Z5820,Z2228,Z2228⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4586,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1614,(R (R Z5440 u91 91) u96 96),Z1614,Z1614⟩,⟨Z2433,(R Z6840 u28 28),Z2433,Z2433⟩,⟨Z3471,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u93 Z628 93),(R Z4987 u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1827,(R (R Z5606 u96 96) u102 102),Z1827,Z1827⟩,⟨(R Z2612 u116 116),(R (R Z7029 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3733⟩,⟨⟨(R Z808 u96 96),(R (R Z5126 u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2046,Z5676,Z2046,Z2046⟩,⟨Z2872,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2872,Z2872⟩,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4186 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z909 86),(R Z5184 u84 84),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u57 Z2089 57),(R Z5736 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),(R (R Z7375 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4430 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u22 22),(R Z5383 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2264 u12 12),Z5860,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3317,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z458,Z4670,Z458,Z458⟩,⟨Z1720,(R Z5469 u91 91),Z1720,Z1720⟩,⟨Z2463,(R (R (R Z6879 u52 52) u108 108) u116 116),Z2463,Z2463⟩,⟨Z3563,(R (R Z7830 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z685,Z5023,Z685,Z685⟩,⟨Z1897,(R Z5626 u96 96),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7133 u28 28) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4282 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z5322 u90 90) u91 91),Z982,Z982⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7459 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4452 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,(R Z5399 u90 90),Z1355,Z1355⟩,⟨Z2339,Z6602,Z2339,Z2339⟩,⟨Z3372,(R (R Z7732 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4939 u90 90) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1760 u102 102),(R Z5495 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5642 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4304 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1112 86),(R (R Z5351 u90 90) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2193,Z5797,Z2193,Z2193⟩,⟨(R u121 Z3047 121),(R (R Z7550 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4523 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2406,Z6761,Z2406,Z2406⟩,⟨Z3422,(R (R Z7759 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z593 76),(R Z4958 u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1805,(R Z5594 u96 96),Z1805,Z1805⟩,⟨Z2570,(R Z6996 u28 28),Z2570,Z2570⟩,Z3696⟩,⟨⟨(R Z779 u12 12),(R (R Z5100 u84 84) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2018 71),(R Z5659 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,(R (R Z7253 u28 28) u108 108),Z2855,Z2855⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5367 u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2236 u108 108),Z5833,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7613,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4607,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),(R Z5445 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R (R Z6844 u28 28) u108 108),Z2438,Z2438⟩,⟨Z3495,(R Z7799 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z637 93),Z4992,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1836,(R Z5610 u96 96),Z1836,Z1836⟩,⟨(R Z2634 u52 52),Z7039,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩,⟨⟨(R u1 Z825 1),(R (R Z5138 u84 84) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2054,Z5687,Z2054,Z2054⟩,⟨Z2876,Z7295,Z2876,Z2876⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4263 u90 90) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z5189 u84 84),Z932,Z932⟩,⟨(R u57 Z2099 57),(R Z5745 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7390 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R Z4435 u96 96),Z269,Z269⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5387 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2306,Z5868,Z2306,Z2306⟩,⟨Z3323,(R (R Z7693 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z463 u12 12),Z4702,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1729,(R Z5474 u91 91),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),Z6893,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3569,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z701 u94 94),Z5032,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1919 u102 102),(R Z5630 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2757,Z7146,Z2757,Z2757⟩,Z3801⟩⟩,⟨⟨⟨Z35,(R Z4288 u90 90),Z35,Z35⟩,⟨Z1023,(R (R Z5326 u90 90) u91 91),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z5772,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z7480,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4456 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R Z5403 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6638 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,(R Z7743 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z532,(R Z4943 u90 90),Z532,Z532⟩,⟨(R Z1764 u102 102),(R Z5501 u91 91),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2518 57),Z6932,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3653⟩,⟨⟨(R u71 Z739 71),(R (R Z5081 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1986 7),(R Z5646 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,Z7199,Z2828,Z2828⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5355 u90 90),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2202,Z5805,Z2202,Z2202⟩,⟨(R Z3069 u91 91),(R (R Z7564 u52 52) u116 116),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4543 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1563,(R (R (R Z5432 u91 91) u96 96) u102 102),Z1563,Z1563⟩,⟨Z2411,Z6788,Z2411,Z2411⟩,⟨Z3428,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4979 u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1816,(R (R Z5598 u96 96) u102 102),Z1816,Z1816⟩,⟨(R (R Z2585 u54 54) u58 58),Z7003,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3712⟩,⟨⟨(R Z784 u12 12),(R (R Z5118 u84 84) u96 96),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2860,Z7262,Z2860,Z2860⟩,Z3885⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4362 u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R (R Z5371 u90 90) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2240 u108 108),Z5841,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7623 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4623,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),(R Z5450 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z6858,Z2443,Z2443⟩,⟨Z3503,(R (R Z7806 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z5003 u102 102),Z652,Z652⟩,⟨Z1851,(R Z5614 u96 96),Z1851,Z1851⟩,⟨Z2656,Z7061,Z2656,Z2656⟩,Z3758⟩,⟨⟨(R u65 Z843 65),(R Z5148 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2073,Z5695,Z2073,Z2073⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7303 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4269 u90 90) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5314 u90 90) u91 91) u96 96),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2117 121),(R Z5752 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),(R (R Z7421 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4440 u96 96),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u57 Z1251 57),(R Z5391 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5958,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R Z7708 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z477 76),Z4730,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1740,(R Z5480 u91 91),Z1740,Z1740⟩,⟨Z2489,(R Z6897 u108 108),Z2489,Z2489⟩,⟨Z3577,(R (R Z7846 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨Z1923,(R Z5634 u96 96),Z1923,Z1923⟩,⟨(R Z2767 u125 125),(R Z7154 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4294 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1053 86),(R (R Z5343 u90 90) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2180,Z5784,Z2180,Z2180⟩,⟨(R u57 Z3029 57),(R (R Z7486 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4463 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),(R Z5407 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z6740,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z7749 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z575 76),(R Z4947 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1788,(R Z5508 u91 91),Z1788,Z1788⟩,⟨(R u121 Z2542 121),(R Z6942 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨(R u71 Z746 71),(R (R Z5085 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1995 7),(R Z5650 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,(R Z7217 u28 28),Z2832,Z2832⟩,Z3860⟩⟩,⟨⟨⟨Z87,(R (R Z4318 u91 91) u96 96),Z87,Z87⟩,⟨Z1129,(R Z5359 u90 90),Z1129,Z1129⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7589 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4554,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1595 93),(R (R Z5436 u91 91) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2429,(R (R Z6804 u52 52) u116 116),Z2429,Z2429⟩,⟨Z3445,Z7779,Z3445,Z3445⟩⟩,⟨⟨(R Z620 u29 29),(R Z4983 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1820,(R (R Z5602 u96 96) u102 102),Z1820,Z1820⟩,⟨(R Z2607 u116 116),Z7024,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3719⟩,⟨⟨(R u76 Z795 76),(R (R Z5122 u84 84) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨Z2865,(R Z7283 u108 108),Z2865,Z2865⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4421 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R Z5375 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z5851,Z2245,Z2245⟩,⟨Z3255,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z421 65),Z4642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),(R (R Z5454 u91 91) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,(R Z6865 u108 108),Z2449,Z2449⟩,⟨Z3515,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨(R Z1867 u116 116),(R Z5618 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2663 u116 116),Z7075,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩,⟨⟨(R u65 Z851 65),(R Z5158 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2077 u102 102),Z5707,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2914,Z7338,Z2914,Z2914⟩,(R (R Z4140 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4181 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,(R Z5176 u84 84),Z879,Z879⟩,⟨(R Z2082 u102 102),(R Z5717 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7359 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4426 u96 96) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,(R Z5380 u90 90),Z1191,Z1191⟩,⟨Z2254,Z5857,Z2254,Z2254⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7671 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4659,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R (R Z5462 u91 91) u102 102),Z1712,Z1712⟩,⟨Z2454,Z6875,Z2454,Z2454⟩,⟨Z3545,(R (R Z7825 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z680,Z5020,Z680,Z680⟩,⟨Z1879,(R Z5623 u96 96),Z1879,Z1879⟩,⟨Z2732,Z7102,Z2732,Z2732⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z5319 u90 90) u91 91),Z971,Z971⟩,⟨(R u121 Z2126 121),Z5758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4448 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1305 30),(R Z5396 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2326,Z6138,Z2326,Z2326⟩,⟨Z3353,(R (R Z7725 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z509,(R Z4912 u84 84),Z509,Z509⟩,⟨Z1754,(R Z5489 u91 91),Z1754,Z1754⟩,⟨(R (R Z2505 u108 108) u128 128),Z6920,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3641,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5639 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7164,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4300 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1103 86),(R (R Z5348 u90 90) u96 96),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2188 u108 108),Z5793,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3034 57),(R (R Z7537 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5412 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2401,(R Z6754 u28 28),Z2401,Z2401⟩,⟨Z3413,(R (R Z7755 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4953 u91 91) u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1797,(R Z5591 u96 96),Z1797,Z1797⟩,⟨(R u121 Z2551 121),Z6986,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩,⟨⟨Z768,(R (R Z5093 u84 84) u91 91),Z768,Z768⟩,⟨(R u71 Z2012 71),(R Z5656 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2852,(R (R Z7246 u52 52) u116 116),Z2852,Z2852⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4331 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5364 u90 90) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,Z5821,Z2232,Z2232⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7603 u52 52) u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4587,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1620 30),(R (R Z5441 u91 91) u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2434,(R Z6841 u28 28),Z2434,Z2434⟩,⟨Z3472,(R (R Z7796 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u93 Z631 93),(R Z4988 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1829,(R (R Z5607 u96 96) u102 102),Z1829,Z1829⟩,⟨Z2613,(R Z7031 u108 108),Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R (R Z5127 u84 84) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2047,Z5678,Z2047,Z2047⟩,⟨Z2873,(R (R Z7290 u52 52) u116 116),Z2873,Z2873⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4254 u90 90) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5186 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z5738 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),Z7383,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4431 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u22 22),(R Z5384 u90 90),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R Z2266 u12 12),Z5861,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3318,(R Z7690 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z459,Z4671,Z459,Z459⟩,⟨Z1723,(R Z5471 u91 91),Z1723,Z1723⟩,⟨Z2472,(R (R Z6881 u52 52) u116 116),Z2472,Z2472⟩,⟨Z3564,(R (R Z7832 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z687,Z5025,Z687,Z687⟩,⟨Z1908,(R Z5627 u96 96),Z1908,Z1908⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4283 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5323 u90 90) u91 91),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2138,Z5766,Z2138,Z2138⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7462,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4453 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5400 u90 90),Z1358,Z1358⟩,⟨(R Z2342 u125 125),Z6606,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R Z7735 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z520 76),(R Z4940 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1761 u102 102),(R Z5496 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2512 57),Z6927,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R (R Z5078 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1977,(R Z5643 u96 96),Z1977,Z1977⟩,⟨Z2825,(R Z7178 u28 28),Z2825,Z2825⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4305 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1114 86),(R (R Z5352 u90 90) u102 102),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2194,Z5799,Z2194,Z2194⟩,⟨(R u121 Z3055 121),(R Z7557 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4527 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z5416 u90 90),Z1553,Z1553⟩,⟨Z2407,(R (R Z6762 u52 52) u116 116),Z2407,Z2407⟩,⟨Z3424,(R Z7760 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4960 u91 91),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1813,(R Z5595 u96 96),Z1813,Z1813⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6997 u28 28) u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R Z780 u12 12),(R (R Z5115 u84 84) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2019 71),(R Z5661 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2856,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2856,Z2856⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4343 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5368 u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2237 u108 108),Z5835,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,(R Z7614 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z386,Z4614,Z386,Z386⟩,⟨(R u1 Z1666 1),(R Z5446 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2439,Z2439⟩,⟨Z3498,(R (R Z7801 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z641 93),Z4996,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1839 u52 52),(R Z5611 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2635 u52 52),Z7050,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨(R u1 Z827 1),(R (R Z5141 u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2055,Z5688,Z2055,Z2055⟩,⟨Z2877,Z7299,Z2877,Z2877⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4264 u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R Z5190 u84 84),Z938,Z938⟩,⟨(R u57 Z2102 57),(R Z5746 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),(R Z7392 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4436 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1235,(R Z5388 u90 90),Z1235,Z1235⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨Z3326,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z467 76),Z4706,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1731,(R Z5476 u91 91),Z1731,Z1731⟩,⟨(R (R Z2480 u46 46) u64 64),Z6894,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3572,(R (R Z7840 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z702 u94 94),Z5034,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1920 u102 102),(R Z5631 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2758,Z7147,Z2758,Z2758⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4290 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5340 u90 90) u96 96),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5773,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R (R Z7481 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4458 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R Z5404 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R Z2347 u125 125),(R (R Z6646 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3380,(R (R Z7744 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z545 u91 91),(R Z4944 u90 90),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1765,(R Z5504 u91 91),Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6938,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩,⟨⟨(R u71 Z740 71),(R (R Z5082 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1987 7),(R Z5647 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2829,(R (R Z7200 u52 52) u116 116),Z2829,Z2829⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5356 u90 90),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2204,Z5809,Z2204,Z2204⟩,⟨Z3071,(R (R Z7566 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R Z4546 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1571,(R (R Z5433 u91 91) u96 96),Z1571,Z1571⟩,⟨Z2413,(R Z6789 u108 108),Z2413,Z2413⟩,⟨Z3430,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4980 u96 96) u102 102),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1817,(R (R Z5599 u96 96) u102 102),Z1817,Z1817⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7010,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R u76 Z785 76),(R (R Z5119 u84 84) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨Z2862,(R (R Z7263 u52 52) u116 116),Z2862,Z2862⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4364 u91 91),Z164,Z164⟩,⟨(R u71 Z1167 71),(R (R Z5372 u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),Z7624,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4627,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),(R Z5451 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,(R Z6859 u108 108),Z2444,Z2444⟩,⟨Z3505,(R Z7808 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z653,(R Z5006 u102 102),Z653,Z653⟩,⟨Z1857,(R Z5615 u96 96),Z1857,Z1857⟩,⟨(R Z2660 u116 116),(R Z7064 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3759⟩,⟨⟨(R u65 Z845 65),(R Z5150 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2074,Z5696,Z2074,Z2074⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7304,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4271 u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R Z5315 u90 90) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),Z5753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7439,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4442 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5392 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5990 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,(R Z7714 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4905 u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1741,(R Z5482 u91 91),Z1741,Z1741⟩,⟨Z2495,(R (R Z6899 u52 52) u116 116),Z2495,Z2495⟩,⟨Z3579,Z7847,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),Z5047,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,(R Z5635 u96 96),Z1925,Z1925⟩,⟨(R Z2769 u125 125),Z7155,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4295 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R (R Z5344 u90 90) u96 96),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R Z2183 u108 108),Z5786,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3030 57),(R (R Z7488 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4464 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1490 93),(R Z5408 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),Z6741,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R (R Z7750 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z577 76),(R Z4948 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1790,(R (R Z5587 u96 96) u102 102),Z1790,Z1790⟩,⟨(R u121 Z2544 121),(R (R Z6944 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3672⟩,⟨⟨(R u71 Z748 71),(R (R Z5086 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1996 7),(R Z5651 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z7220,Z2836,Z2836⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4319 u91 91) u96 96),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5360 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z5815,Z2213,Z2213⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5437 u91 91) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2430,Z6810,Z2430,Z2430⟩,⟨Z3446,(R (R Z7780 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4984 u96 96),Z621,Z621⟩,⟨Z1822,(R (R Z5603 u96 96) u102 102),Z1822,Z1822⟩,⟨(R Z2608 u116 116),(R (R Z7025 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3722⟩,⟨⟨(R u76 Z797 76),(R (R Z5123 u84 84) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2042,Z5671,Z2042,Z2042⟩,⟨Z2866,Z7284,Z2866,Z2866⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4422 u96 96),Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5376 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z5852,Z2247,Z2247⟩,⟨Z3256,(R (R Z7630 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R (R Z5455 u91 91) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2450,Z6866,Z2450,Z2450⟩,⟨Z3519,(R (R Z7815 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u30 Z658 30),Z5016,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5619 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2664 u116 116),Z7077,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩,⟨⟨(R u65 Z853 65),(R Z5161 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2078 u102 102),(R Z5709 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2920,Z7340,Z2920,Z2920⟩,(R (R Z4147 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4182 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u22 22),(R Z5181 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2083,(R Z5723 u102 102),Z2083,Z2083⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4427 u96 96) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,(R Z5381 u90 90),Z1200,Z1200⟩,⟨Z2256,Z5858,Z2256,Z2256⟩,⟨(R (R Z3261 u125 125) u128 128),Z7679,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z436,Z4663,Z436,Z436⟩,⟨Z1715,(R Z5465 u91 91),Z1715,Z1715⟩,⟨Z2459,(R (R Z6876 u52 52) u116 116),Z2459,Z2459⟩,⟨Z3547,(R Z7827 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z682,Z5021,Z682,Z682⟩,⟨Z1893,(R Z5624 u96 96),Z1893,Z1893⟩,⟨Z2735,(R (R Z7116 u52 52) u116 116),Z2735,Z2735⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4278 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R (R Z5320 u90 90) u91 91),Z973,Z973⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z7450 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4450 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5397 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2330,Z6506,Z2330,Z2330⟩,⟨Z3357,(R Z7727 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z514 u12 12),(R Z4919 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1758,(R Z5490 u91 91),Z1758,Z1758⟩,⟨(R (R Z2506 u108 108) u128 128),Z6924,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3642,(R (R Z7852 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5640 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R (R Z7165 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4302 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1105 86),(R (R Z5349 u90 90) u96 96),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨(R u121 Z3045 121),(R (R Z7544 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4510,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5413 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2402,Z6757,Z2402,Z2402⟩,⟨Z3415,(R Z7756 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4955 u91 91) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1799,(R Z5592 u96 96),Z1799,Z1799⟩,⟨Z2556,(R Z6993 u28 28),Z2556,Z2556⟩,Z3690⟩,⟨⟨Z774,(R (R Z5095 u84 84) u91 91),Z774,Z774⟩,⟨(R u71 Z2013 71),(R Z5657 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2853,(R Z7250 u28 28),Z2853,Z2853⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5365 u90 90) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,Z5830,Z2233,Z2233⟩,⟨(R u126 Z3204 126),Z7607,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4590,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5442 u91 91) u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2435,(R Z6842 u28 28),Z2435,Z2435⟩,⟨Z3477,Z7797,Z3477,Z3477⟩⟩,⟨⟨Z632,(R Z4989 u96 96),Z632,Z632⟩,⟨Z1831,(R Z5608 u96 96),Z1831,Z1831⟩,⟨Z2625,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2625,Z2625⟩,Z3737⟩,⟨⟨(R u1 Z817 1),(R Z5128 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2052,Z5683,Z2052,Z2052⟩,⟨Z2874,(R (R Z7292 u52 52) u116 116),Z2874,Z2874⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4261 u90 90) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5187 u84 84),Z917,Z917⟩,⟨(R u57 Z2093 57),(R Z5741 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),(R Z7388 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4432 u96 96),Z247,Z247⟩,⟨(R u86 Z1212 86),(R Z5385 u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2267 u12 12),Z5864,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3319,(R Z7691 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z461 u12 12),Z4686,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1724,(R Z5472 u91 91),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6883 u52 52) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3566,(R (R Z7835 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z696,Z5027,Z696,Z696⟩,⟨Z1911,(R Z5628 u96 96),Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7143 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4286 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5324 u90 90) u91 91),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2145,Z5768,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7472 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4454 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5401 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),(R Z6614 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4941 u90 90) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1762,(R Z5497 u91 91),Z1762,Z1762⟩,⟨(R u57 Z2515 57),(R Z6928 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z5079 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1981 7),(R Z5644 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z7197,Z2826,Z2826⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1121 86),(R Z5353 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2196,Z5800,Z2196,Z2196⟩,⟨(R u121 Z3056 121),(R Z7561 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4531 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1558,(R Z5417 u90 90),Z1558,Z1558⟩,⟨Z2408,(R Z6775 u108 108),Z2408,Z2408⟩,⟨Z3425,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4962 u91 91),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1814,(R Z5596 u96 96),Z1814,Z1814⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6998 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5116 u84 84) u96 96) u102 102),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u71 Z2021 71),(R Z5662 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z7258,Z2857,Z2857⟩,Z3883⟩⟩,⟨⟨⟨Z141,(R Z4355 u91 91),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5369 u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2238 u108 108),Z5836,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3231,(R (R Z7616 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z387,Z4618,Z387,Z387⟩,⟨(R u1 Z1672 1),(R Z5447 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,(R (R Z6854 u52 52) u116 116),Z2440,Z2440⟩,⟨Z3500,Z7803,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z644 93),Z5000,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1845,(R Z5612 u96 96),Z1845,Z1845⟩,⟨(R Z2637 u52 52),Z7054,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3756⟩,⟨⟨Z833,(R (R Z5145 u84 84) u102 102),Z833,Z833⟩,⟨Z2061,Z5691,Z2061,Z2061⟩,⟨Z2878,Z7300,Z2878,Z2878⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5191 u84 84),Z940,Z940⟩,⟨(R u121 Z2112 121),(R Z5748 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),(R (R Z7409 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4438 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u57 Z1239 57),(R Z5389 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5871,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,(R (R Z7703 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z470 76),Z4716,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1732,(R Z5477 u91 91),Z1732,Z1732⟩,⟨Z2482,Z6895,Z2482,Z2482⟩,⟨Z3574,(R (R Z7842 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z703 u94 94),Z5038,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1921 u102 102),(R Z5632 u96 96),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2761,(R Z7148 u108 108),Z2761,Z2761⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4291 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z5341 u90 90) u96 96) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5777,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z7483 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4459 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1484 93),(R Z5405 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2377 126),(R Z6727 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7745 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z573 76),(R Z4945 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1773,(R Z5505 u91 91),Z1773,Z1773⟩,⟨(R u121 Z2538 121),Z6939,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R (R Z5083 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),(R Z5648 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z7212,Z2830,Z2830⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5357 u90 90),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2207,Z5810,Z2207,Z2207⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7581,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4548 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1572,(R (R Z5434 u91 91) u96 96),Z1572,Z1572⟩,⟨Z2423,(R (R Z6791 u52 52) u116 116),Z2423,Z2423⟩,⟨Z3441,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4981 u96 96),Z599,Z599⟩,⟨Z1818,(R (R Z5600 u96 96) u102 102),Z1818,Z1818⟩,⟨Z2596,(R (R Z7020 u52 52) u116 116),Z2596,Z2596⟩,Z3716⟩,⟨⟨Z788,(R (R Z5120 u84 84) u96 96),Z788,Z788⟩,⟨Z2033,Z5667,Z2033,Z2033⟩,⟨Z2863,(R (R Z7276 u52 52) u116 116),Z2863,Z2863⟩,Z3967⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4366 u91 91),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1169 71),(R Z5373 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z5846,Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7625 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4635,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),(R Z5452 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2446,(R (R Z6861 u52 52) u116 116),Z2446,Z2446⟩,⟨Z3509,(R (R Z7810 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨Z654,(R Z5007 u102 102),Z654,Z654⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5616 u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2661 u116 116),Z7068,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3760⟩,⟨⟨(R u65 Z847 65),(R Z5155 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2075,Z5703,Z2075,Z2075⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7327,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4137 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4273 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5316 u90 90) u91 91) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R (R Z7442 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4443 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5393 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2321 u61 61),Z5998,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R (R Z7716 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4908 u84 84) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1746,(R Z5483 u91 91),Z1746,Z1746⟩,⟨(R (R Z2501 u108 108) u128 128),Z6901,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3613,(R (R Z7848 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),Z5050,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,(R Z5636 u96 96),Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R (R Z7156 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4297 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1056 86),(R (R Z5345 u90 90) u96 96),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R Z2185 u108 108),Z5788,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3031 57),(R (R Z7499 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4466 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5409 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z6743,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R Z7751 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z578 76),(R Z4949 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1791,(R Z5588 u96 96),Z1791,Z1791⟩,⟨(R u121 Z2547 121),(R (R Z6957 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3674⟩,⟨⟨(R u71 Z749 71),(R (R Z5087 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1997 7),(R Z5652 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z7222,Z2839,Z2839⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4320 u91 91) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5361 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2215,Z5816,Z2215,Z2215⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7592 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1608 30),(R (R Z5438 u91 91) u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2431,(R (R Z6816 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3469,(R (R Z7789 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z625 u29 29),(R Z4985 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1823,(R (R Z5604 u96 96) u102 102),Z1823,Z1823⟩,⟨(R Z2610 u116 116),Z7026,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3725⟩,⟨⟨Z799,(R (R Z5124 u84 84) u96 96),Z799,Z799⟩,⟨Z2044,Z5672,Z2044,Z2044⟩,⟨Z2868,(R (R Z7285 u52 52) u116 116),Z2868,Z2868⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4423 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5377 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z5853,Z2248,Z2248⟩,⟨Z3257,(R (R Z7632 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),Z4646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),(R (R Z5456 u91 91) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,(R (R Z6867 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3521,(R (R Z7817 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z663,Z5017,Z663,Z663⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5620 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2665,(R Z7078 u108 108),Z2665,Z2665⟩,Z3776⟩,⟨⟨(R u65 Z856 65),(R Z5163 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2079 u102 102),(R Z5712 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7354 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R Z4154 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31243 ok31243)
